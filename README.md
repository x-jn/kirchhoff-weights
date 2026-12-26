# Spectral weights and damping in the Kirchhoff equation

Jianuo Xu · [Paper](paper/main.pdf) · [Source ZIP](paper/source.zip) · Lean 4

[Manuscript](paper/main.tex) · [Lean entry](Solution.lean) · [26 formal statements](RESULTS.md) · [Verification](VERIFICATION.md) · [Sources](PROVENANCE.md)

For a nonnegative self-adjoint operator $A$ write $\lambda$ for the frequency of $\sqrt A$. We study

$$
u''+2\gamma(\sqrt A)u'+m(\|A^{1/2}u\|^2)Au=0.
$$

The criterion for the string with $m(s)=1+s$ is the size of

$$
\mathcal I(\gamma,\varphi)=\int_1^\infty
(1+\gamma(\lambda))(\varphi(\lambda)+\gamma(\lambda))\lambda^{-2}\,d\lambda.
$$

At zero damping this is $\int_1^\infty\varphi(\lambda)\lambda^{-2}\,d\lambda$. The weight is nonnegative and nondecreasing on $[1,\infty)$. The classification assumes nonnegative nondecreasing damping on $[0,\infty)$ with $(1+\gamma(\lambda))/\lambda^\theta$ nonincreasing for $\lambda\ge1$ and some $\theta<1$. A separate positive theorem allows Borel damping of at most linear growth with a suitable continuous minorant.

## Main results

* [The integral criterion](Unified/JoinThreshold.lean) separates global solvability from finite-time blow-up on the string. The [positive direction](Damping/ComplexGlobal.lean) holds for every nonnegative self-adjoint operator on a real or complex Hilbert space and every locally Lipschitz law bounded below by a positive constant. One radius $r>0$ suffices, with the factor $\lambda^3$ on the squared displacement and $\lambda$ on the squared velocity. The [Osgood theorem](checks/Stieltjes.lean) uses a minorant and allows a Borel damping function of at most linear growth.
* In the [finite case](Unified/JoinString.lean) a single smooth real solution has data in every specified exponential class at every positive radius. Every higher energy norm diverges in the full left limit. The energy pair has no strong trace. The lifetime and total dissipated energy can both be arbitrarily small. The construction uses the same four [certified connections](checks/Chain.lean) throughout. For [a fixed waiting family](Unified/WaitTheorem.lean), the starting scale can depend on that family. Above it the conclusion holds at every scale, with one frequency array for all stages.
* For $\gamma=0$ the [Denjoy–Carleman criterion](checks/DenjoyCarleman.lean) uses the odd periodic derivative classes. In the quasi-analytic case all Roumieu data give global solutions. In the other case one pair of Beurling data blows up. [Bounded damping](checks/BoundedDC.lean) admits the same distinction under the damping hypotheses above.
* For $\delta\lambda^{2\sigma}$, $\delta>0$ and $0\le\sigma\le1/2$, the [sharp smooth-data threshold](checks/SharpPowers.lean) is $\sigma=1/4$. The half-power endpoint uses a minorant. Below the threshold, data at Gevrey order $1/(1-2\sigma)$ are global, and a single blow-up pair belongs to all higher orders. In the [constant-friction equation](checks/SharpFriction.lean) the pair can depend on $\varepsilon$. The obstruction concerns strong solutions in the class specified in the paper. Weak continuation remains a separate question.
* For a real Hilbert space and $m(s)=1+s$, [the operator theorem](checks/Operators.lean) assumes that every sufficiently high frequency is within a fixed distance of the spectrum of $\sqrt A$. It allows purely continuous spectrum. It uses finite-dimensional center paths and reconstructs the solution on nonzero spectral projections. One choice of initial data and physical curves works in all spectral representations.
* The [open set](checks/Domains.lean) and [manifold](checks/Manifolds.lean) theorems treat the closure of the compactly supported gradient and the full weak gradient. This specifies the realizations even on incomplete manifolds. Smoothness holds in the interior. On bounded smooth Euclidean domains the representatives are smooth up to the boundary and satisfy the corresponding Dirichlet or Neumann condition.

## Relation to earlier work

The undamped global direction comes from [Ghisi and Gobbino, Theorem 2.1](https://arxiv.org/abs/1003.5995v1). The proof here treats nondecreasing weights directly. The converse uses the same certified finite chain as the [unforced string construction](https://hexagonmath.org/abs/2612.07938v1). The [earlier Gevrey examples](https://hexagonmath.org/abs/2612.08078v1) are special cases. The [work on optimal rates](https://hexagonmath.org/abs/2612.08138v1) also covers iterated logarithms at any fixed finite depth. The [sparse staircase example](checks/SparseJumps.lean) separates the present criterion from its quadratic phase test. The [boundary examples](checks/BoundaryWeights.lean) give the two alternatives for every iterated-logarithm exponent and show why replacing the velocity weight $n$ by $n^3$ excludes some global data even at a smaller exponential radius. Here we choose the waiting times for each weight and damping profile, control the loss of energy over the entire cascade and replace eigenvectors by spectral projections in the operator result.

For constant friction we interpret [Ghisi and Gobbino, §7, Open problem 1](https://arxiv.org/abs/0912.3694v1) in the solution class of their Theorem 5.1 and (4.3). Each fixed mass has its own counterexample. This is compatible with global solvability for sufficiently small mass once the data have been fixed.

## Reading the formal statements

[Challenge.lean](Challenge.lean) gives the statements in the namespace `Kirchhoff.Registration`, with Mathlib as its only source of imports. Its proof holes belong exclusively to this separate specification. [Solution.lean](Solution.lean) imports the proofs and does not depend on the specification. [These examples](checks/Registration.lean) import Solution and apply each theorem to its full list of hypotheses. The [verification record](VERIFICATION.md) documents the local checks.

## Reproduction

Use Lean and Lake from [lean-toolchain](lean-toolchain) with the exact dependencies in [lake-manifest.json](lake-manifest.json). From the repository root, populate a new dependency cache with `lake exe cache get` if needed. The script inspects the source closure and then checks that Mathlib has prebuilt objects. Stop if that check fails and resolve the missing cache before building the project.

```sh
export LEAN_NUM_THREADS=1
python3 -I scripts/verify.py --run
```

The paper needs Python 3, a TeX distribution with pdfLaTeX and latexmk, and Poppler's pdftotext. Run

```sh
python3 -I scripts/build-paper.py
```

This writes `output/pdf/main.pdf`, `output/pdf/source.zip` and `output/pdf/SHA256SUMS` after two independent compilations with shell escape disabled. Extracting the ZIP requires no auxiliary files from the original manuscripts. The source archive contains only thirteen TeX files. It uses the list environments provided by LaTeX.

Original material is licensed under [CC BY 4.0](LICENSE). Earlier mathematical work and software retain their authorship and licenses. See [formalization.yaml](formalization.yaml) for the source relationships, scope, production process and review record.
