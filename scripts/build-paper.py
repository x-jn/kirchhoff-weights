#!/usr/bin/env python3
"""Build the paper in isolation, compile the ZIP, and compare both PDFs."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "paper"
DEFAULT_EPOCH = 1798258510
LATEX = [
    "latexmk", "-norc", "-pdf",
    "-pdflatex=pdflatex -no-shell-escape -file-line-error "
    "-interaction=nonstopmode -halt-on-error %O %S", "main.tex",
]


def compile_pdf(work: Path, epoch: int) -> bytes:
    env = os.environ.copy()
    for name in ("TEXINPUTS", "BIBINPUTS", "BSTINPUTS", "TEXMFOUTPUT"):
        env.pop(name, None)
    env.update(TZ="UTC", SOURCE_DATE_EPOCH=str(epoch), FORCE_SOURCE_DATE="1")
    job = subprocess.run(LATEX, cwd=work, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, errors="replace")
    if job.returncode:
        raise SystemExit(job.stdout[-3500:])
    log = (work / "main.log").read_text(errors="replace")
    pdf = work / "main.pdf"
    if not pdf.is_file():
        raise SystemExit("The typesetter did not produce main.pdf.")
    problems = [line for line in log.splitlines()
                if re.search(r"undefined|multiply defined|Overfull|Missing character:|"
                             r"Rerun to get|LaTeX Error|destination with the same", line)]
    if problems:
        raise SystemExit("\n".join(problems))
    parsed = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"])
    if b"??" in parsed:
        raise SystemExit("Unresolved references in the PDF.")
    print(f"Checked {parsed.count(bytes([12]))} pages.")
    return pdf.read_bytes()


def build(destination: Path, epoch: int) -> None:
    stamp = datetime.fromtimestamp(epoch, timezone.utc).timetuple()[:6]
    files = sorted(TEX.glob("*.tex"))
    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=destination) as tmp:
        base = Path(tmp)
        src, unpacked = base / "first", base / "unpacked"
        src.mkdir()
        archive = base / "source.zip"
        with zipfile.ZipFile(archive, "w") as z:
            for file in files:
                info = zipfile.ZipInfo(file.name, stamp)
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                data = file.read_bytes()
                (src / file.name).write_bytes(data)
                z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
        pdf = compile_pdf(src, epoch)
        with zipfile.ZipFile(archive) as z:
            z.extractall(unpacked)
        if compile_pdf(unpacked, epoch) != pdf:
            raise SystemExit("The two PDFs differ.")
        result = [src / "main.pdf", archive]
        digest = "".join(f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.name}\n"
                         for f in result)
        manifest = base / "SHA256SUMS"
        manifest.write_text(digest)
        for f in [*result, manifest]:
            f.replace(destination / f.name)
        print(digest, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / "output" / "pdf")
    parser.add_argument("--epoch", type=int, default=DEFAULT_EPOCH)
    parsed_args = parser.parse_args()
    build(parsed_args.out.resolve(), parsed_args.epoch)
