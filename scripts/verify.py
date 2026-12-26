#!/usr/bin/env python3
"""Check project sources or build and audit the Lean acceptance tests."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import NamedTuple, Sequence

ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = ("Kirchhoff", "Weights", "Damping", "Unified")
TEST_DIRS = ("checks", "Verification")
EXTERNAL_ROOTS = {"Init", "Lean", "Std", "Mathlib"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class VerificationError(Exception):
    """A source, command or axiom check failed."""


class Test(NamedTuple):
    path: Path
    targets: tuple[str, ...]


# Skip nested block comments separately. A prime following a name is part
# of the identifier in Lean, so only recognize standalone character literals.
LITERAL = re.compile(
    r"""--[^\n]*|/-|(?<![\w'])r(?P<hashes>\#*)"|"(?:[^"\\]|\\.)*"|"|"""
    r"""(?<![\w'])'(?:[^'\\\n]|\\.)'|«[^»]*»""",
    re.DOTALL,
)
BLOCK = re.compile(r"/-|-/")


def code_only(text: str) -> str:
    """Mask comments and literals while preserving line numbers."""
    pieces = []
    pos = 0
    while match := LITERAL.search(text, pos):
        pieces.append(text[pos:match.start()])
        token = match.group()
        pos = match.end()
        if token.startswith("«"):
            pieces.append(token)  # A quoted Lean identifier.
            continue
        if token == "/-":
            depth = 1
            for delimiter in BLOCK.finditer(text, pos):
                depth += 1 if delimiter.group() == "/-" else -1
                if depth == 0:
                    pos = delimiter.end()
                    break
            else:
                raise VerificationError("unterminated block comment")
        elif match["hashes"] is not None:
            terminator = '"' + match["hashes"]
            end = text.find(terminator, pos)
            if end < 0:
                raise VerificationError("unterminated raw string")
            pos = end + len(terminator)
        elif token == '"':
            raise VerificationError("unterminated string")
        # A literal can supply the entire body of an example.
        replacement = " " if token.startswith(("--", "/-")) else " _ "
        pieces.append(replacement + "\n" * text.count("\n", match.start(), pos))
    pieces.append(text[pos:])
    return "".join(pieces)


NAME = r"[\w'?!]+(?:\.[\w'?!]+)*"
HEADER = re.compile(
    rf"\s*(?:module|prelude|(?:(?:public|meta)\s+)*import\s+(?:all\s+)?({NAME}))(?=\s|$)"
)
PRINT = re.compile(r"#print\s+axioms\b")
FORBIDDEN = re.compile(
    r"(?<![\w'])"
    r"(?:sorry|admit|axioms?|sorryAx|mkSorry|mkLabeledSorry|native_decide|"
    r"ofReduceBool|ofReduceNat|trustCompiler|proof_wanted|unsafe|implemented_by|"
    r"decide!?(?:\s+[+-]\w+)*\s*\+native)(?![\w'])"
)
MODIFIERS = r"(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|public|noncomputable)\s+)*"
PROOF = re.compile(
    rf"(?m)^[ \t]*{MODIFIERS}(?:theorem\s+{NAME}|example\b)"
)
COMMAND = re.compile(
    rf"(?m)^[ \t]*{MODIFIERS}(?:#|(?:theorem|example|lemma|def|abbrev|end|namespace|section|import)\b)"
)


def imports(code: str) -> list[str]:
    """Read the import header before the first body command."""
    result = []
    pos = 0
    while match := HEADER.match(code, pos):
        if match[1]:
            result.append(match[1])
        pos = match.end()
    return result


def has_proof(code: str) -> bool:
    """Require a declaration and proof body. Lean checks the proof in --run."""
    for match in PROOF.finditer(code):
        end = COMMAND.search(code, match.end())
        body = code[match.end():end.start() if end else None]
        if re.search(r":=\s*\S|(?m:^\s*\|[^\n]*=>\s*\S)", body):
            return True
    return False


def axiom_targets(code: str) -> tuple[str, ...]:
    targets = []
    for command in PRINT.finditer(code):
        target = re.match(rf"\s+({NAME})(?=\s|$)", code[command.end():])
        if not target:
            raise VerificationError("expected a declaration name after #print axioms")
        targets.append(target[1])
    if not targets:
        raise VerificationError("missing #print axioms")
    return tuple(targets)


def verify_sources(root: Path) -> list[Test]:
    """Inspect the entry point and all local dependencies of it and the tests."""
    errors = []
    required = set()
    test_paths = []
    for directory in (*LIBRARIES, *TEST_DIRS):
        paths = sorted(p.relative_to(root) for p in (root / directory).rglob("*.lean"))
        if not paths:
            errors.append(f"{directory}/ contains no Lean files")
        if directory in LIBRARIES:
            required.update(paths)
        else:
            test_paths.extend(paths)

    visited: set[Path] = set()
    tests: dict[Path, Test] = {}

    def visit(paths: Sequence[Path]) -> None:
        pending = list(paths)
        while pending:
            path = pending.pop()
            if path in visited:
                continue
            visited.add(path)
            try:
                code = code_only((root / path).read_text(encoding="utf-8-sig"))
            except (OSError, UnicodeError, VerificationError) as exc:
                errors.append(f"{path}: {exc}")
                continue
            # Allow 'axioms' only in the inspection command.
            masked = PRINT.sub(lambda m: m.group().replace("axioms", "      "), code)
            for bad in FORBIDDEN.finditer(masked):
                line = code.count("\n", 0, bad.start()) + 1
                errors.append(f"{path}:{line}: forbidden {bad.group()!r}")

            names = imports(code)
            for name in names:
                source = Path(*name.split(".")).with_suffix(".lean")
                if (root / source).is_file():
                    pending.append(source)
                elif name.partition(".")[0] not in EXTERNAL_ROOTS:
                    errors.append(f"{path}: unresolved import {name}")
            if path in test_paths:
                if "Solution" not in names:
                    errors.append(f"{path}: missing import Solution")
                if not has_proof(code):
                    errors.append(f"{path}: expected a theorem or example with a proof")
                try:
                    tests[path] = Test(path, axiom_targets(code))
                except VerificationError as exc:
                    errors.append(f"{path}: {exc}")

    visit([Path("Solution.lean")])
    # Imports unique to an acceptance test cannot establish library coverage.
    missing = sorted(required - visited)
    errors.extend(f"{path}: unreachable from Solution" for path in missing)
    visit([*missing, *test_paths])
    print(f"Sources: {len(required) - len(missing)}/{len(required)} library files reachable, "
          f"{len(visited)} local files inspected, {len(test_paths)} tests, "
          f"{sum(len(t.targets) for t in tests.values())} requested axiom reports.", flush=True)
    if errors:
        raise VerificationError("\n".join(errors))
    return [tests[path] for path in test_paths]


# Lean wraps long axiom lists. Keep the brackets in this grammar so a
# truncated report cannot be silently accepted as a shorter list.
AXIOM_REPORT = re.compile(
    r"(?m)^[ \t]*(?:(?:[^\n]*?:\d+:\d+:\s*)?info:\s*)?'(?P<name>\S+)'\s+"
    r"(?:depends\s+on\s+axioms:\s*\[(?P<items>[^\[\]]*)\]"
    r"|does\s+not\s+depend\s+on\s+any\s+axioms\.?)[ \t]*$"
)


# A zero process status alone can coexist with a placeholder in a compiled
# declaration. Require review of skipped tactic blocks as well.
SUSPECT = re.compile(r"declaration uses ['`]?sorry\b|this tactic is never executed")


def check_diagnostics(output: str) -> None:
    if bad := SUSPECT.search(output):
        raise VerificationError(f"Lean diagnostic requires review: {bad.group()}")


def audit_log(output: str, targets: Sequence[str]) -> int:
    """Match every request to a complete report and check its dependencies."""
    output = re.sub(r"\x1b\[[0-9;]*m", "", output).replace("\r\n", "\n")
    check_diagnostics(output)
    reports = list(AXIOM_REPORT.finditer(output))
    leftover = AXIOM_REPORT.sub("", output)
    if re.search(r"\b(?:depends\s+on|depend\s+on\s+any)\s+axioms\b", leftover):
        raise VerificationError("malformed or incomplete axiom report")
    if not targets or len(reports) != len(targets):
        raise VerificationError(f"expected {len(targets)} axiom reports, got {len(reports)}")

    names = []
    for report in reports:
        name = report["name"]
        names.append(name)
        items = (report["items"] or "").strip()
        if items:
            disallowed = {x.strip() for x in items.split(",")} - ALLOWED_AXIOMS
            if disallowed:
                raise VerificationError(f"{name}: invalid axiom list {items!r}")

    # A name local to a namespace may be expanded by Lean. Consume full
    # names first so that e.g. A.f and f can both be requested.
    for target in sorted(targets, key=lambda s: s.count("."), reverse=True):
        target = target.removeprefix("_root_.")
        match = next((n for n in names if n == target or n.endswith("." + target)), None)
        if match is None:
            raise VerificationError(f"missing axiom report for {target}")
        names.remove(match)
    return len(reports)


def command(root: Path, args: list[str], *, capture: bool = False) -> str:
    print("+", *args, flush=True)
    result = subprocess.run(
        args, cwd=root, env={**os.environ, "LEAN_NUM_THREADS": "1"},
        stdout=subprocess.PIPE if capture else None, stderr=subprocess.STDOUT,
        encoding="utf-8", errors="replace",
    )
    if result.stdout:
        print(result.stdout, end="")
    if result.returncode:
        raise VerificationError(f"{' '.join(args)} exited with status {result.returncode}")
    return result.stdout or ""


def specification(root: Path) -> tuple[int, int]:
    """Check the independent statement file, the target list and the application names."""
    config_path = root / "comparator.json"
    challenge = root / "Challenge.lean"
    if config_path.is_symlink() or challenge.is_symlink() or config_path.stat().st_size > 1024**2:
        raise VerificationError("invalid specification paths or oversized configuration")
    try:
        cfg = json.loads(config_path.read_text(encoding="utf-8"))
    except ValueError as exc:
        raise VerificationError("invalid comparator.json") from exc
    if not isinstance(cfg, dict) or set(cfg) != {
        "challenge_module", "solution_module", "theorem_names", "permitted_axioms"
    }:
        raise VerificationError("unexpected comparator configuration")
    if (cfg["challenge_module"], cfg["solution_module"]) != ("Challenge", "Solution"):
        raise VerificationError("unexpected module names")
    if cfg["permitted_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
        raise VerificationError("unexpected permissions for axioms")

    raw = challenge.read_bytes()
    if len(raw) > 100 * 1024 or len(raw.splitlines()) > 1000:
        raise VerificationError("oversized Challenge")
    code = code_only(raw.decode("utf-8"))
    refs = imports(code)
    if not refs or any(not n.startswith("Mathlib.") for n in refs):
        raise VerificationError("expected only Mathlib imports in Challenge")
    declarations = re.findall(rf"(?m)^theorem\s+({NAME})", code)
    definitions = re.findall(rf"(?m)^(?:def|abbrev)\s+({NAME})", code)
    targets = ["Kirchhoff.Registration." + t for t in declarations]
    if not targets or targets != cfg["theorem_names"] or len(targets) != len(set(targets)):
        raise VerificationError("mismatch between Challenge and comparator.json")
    by_hole = re.compile(r"(?m):=\s+by\s+sorry[ \t]*$")
    remainder, count = by_hole.subn(" ", code)
    if count != len(targets) or FORBIDDEN.search(remainder):
        raise VerificationError("unexpected use of a placeholder or axiom in Challenge")
    examples = code_only((root / "checks/Registration.lean").read_text(encoding="utf-8"))
    if list(axiom_targets(examples)) != targets:
        raise VerificationError("incomplete registration application list")
    if len(re.findall(r"(?m)^example\b", examples)) != len(targets):
        raise VerificationError("expected one full application per compared statement")
    for theorem in declarations:
        if not re.search(rf"\b(?:apply|exact)\s+{re.escape(theorem)}(?:\s|$)", examples):
            raise VerificationError(f"missing example for {theorem}")
    print(f"Specification: {len(targets)} theorems, {len(definitions)} definitions, "
          f"{len(refs)} Mathlib imports, {len(raw.splitlines())} lines, {len(raw)} bytes.")
    return len(targets), len(definitions)


def module_layout(root: Path) -> None:
    """Check all shipped Lean sources, including the comparison and audit programs."""
    paths = [root / n for n in ("Solution.lean", "Challenge.lean")]
    for directory in (*LIBRARIES, *TEST_DIRS, "scripts"):
        paths.extend((root / directory).rglob("*.lean"))
    for path in paths:
        if path.is_symlink():
            raise VerificationError(f"{path}: symbolic link")
        raw = path.read_bytes()
        if len(raw.splitlines()) > 10000:
            raise VerificationError(f"{path}: more than 10,000 lines")
        if not re.match(r"\s*module\b", code_only(raw.decode("utf-8-sig"))):
            raise VerificationError(f"{path}: missing module header")
    print(f"Module layout: {len(paths)} Lean files.")


def run(root: Path, tests: Sequence[Test], counts: tuple[int, int]) -> None:
    command(root, ["lake", "--no-build", "build", "+Mathlib:olean"])
    check_diagnostics(command(root, ["lake", "build"], capture=True))
    audit = command(root, ["lake", "env", "lean", "-j1", "scripts/Audit.lean"], capture=True)
    check_diagnostics(audit)
    if not re.search(r"Audited [1-9][0-9]* local declarations\.", audit):
        raise VerificationError("missing module-wide axiom audit")
    command(root, ["lake", "build", "Challenge"])
    result = command(root, ["lake", "env", "lean", "-j1", "scripts/Compare.lean"], capture=True)
    check_diagnostics(result)
    expected = f"Compared {counts[0]} theorem types and {counts[1]} definitions over "
    if expected not in result:
        raise VerificationError("missing statement comparison")
    total = 0
    failures = []
    for test in tests:
        args = ["lake", "env", "lean", "-j1", test.path.as_posix()]
        try:
            output = command(root, args, capture=True)
            count = audit_log(output, test.targets)
        except VerificationError as exc:
            failures.append(f"{test.path}: {exc}")
            continue
        total += count
        print(f"{test.path}: {count} axiom reports verified.")
    if failures:
        raise VerificationError("\n".join(failures))
    print(f"Verified {len(tests)} tests and {total} axiom reports.")


def main(argv: Sequence[str] | None = None, *, root: Path = ROOT) -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--sources", action="store_true", help="inspect sources without invoking Lean")
    mode.add_argument("--run", action="store_true", help="inspect sources, build and check all tests")
    args = parser.parse_args(argv)
    try:
        counts = specification(root)
        module_layout(root)
        tests = verify_sources(root)
        if args.run:
            run(root, tests, counts)
        else:
            print("Source checks passed. Lean was not invoked.")
    except (OSError, VerificationError) as exc:
        print(f"Verification failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
