# Sources and scope

## The article

Jianuo Xu, [*Spectral weights and damping in the Kirchhoff equation*](paper/main.pdf). The [source archive](paper/source.zip) contains the complete English manuscript in thirteen TeX files. The paper and Lean development were revised together. [RESULTS.md](RESULTS.md) links the statements, proofs and applications by theorem. The author, production methods and review record are in [formalization.yaml](formalization.yaml).

## Earlier results and formal proofs

* The [unforced string paper](https://hexagonmath.org/abs/2612.07938v1) supplies the joint finite chain of four connections. Its [formalization](https://github.com/x-jn/kirchhoff-blowup/tree/4b330a2d82b80b1d2d35148af923ff28271aed96) includes the certified estimates. The present construction uses those same connections for all the required passive tests. See [the chain tests](checks/Chain.lean).
* The [bounded-domain revision](https://hexagonmath.org/abs/2612.07938v2) and [its spectral argument](https://github.com/x-jn/kirchhoff-blowup/blob/78f1f4e147152ae08450b23452da69b071dfae82/Kirchhoff/Spectral.lean) use eigenvectors. Here spectral projections of arbitrarily narrow intervals suffice. The proof constructs a trajectory for an arbitrary admissible real operator with the spectral cover, including in the absence of eigenvectors.
* The [Gevrey paper](https://hexagonmath.org/abs/2612.08078v1) proves special cases for the unforced string. The 754 Lean files of the [earlier Kirchhoff tree](https://github.com/x-jn/kirchhoff-gevrey/tree/ce2beb3e420baa4b9fc26f1520cacfe27ef0c743/Kirchhoff) are included unchanged. This development also includes five [SpatialGevrey modules](Kirchhoff/SpatialGevrey) by the same author for the relation between spectral estimates and spatial derivatives. These five files are additional to the linked revision.
* The [paper on optimal rates](https://hexagonmath.org/abs/2612.08138v1) and its [formalization](https://github.com/x-jn/kirchhoff-sharp-rates/tree/975eb03a286ab8f9da112fa3f8f11676f4ff1ddd) concern a different question. They give sharp rates for prescribed spectral radii and a test that includes iterated logarithms. The current proof uses the earlier finite chain independently. It applies to the increasing Lipschitz weight in Proposition 10 of that paper. A separate [staircase example](checks/SparseJumps.lean) fails comparison with any positive weight satisfying its condition (2.9), even on the integers.
* The positive direction for zero damping builds on [Ghisi and Gobbino, Theorem 2.1](https://arxiv.org/abs/1003.5995v1). Its extension to discontinuous nondecreasing weights is proved in Lean. The [strong damping results](https://arxiv.org/abs/1408.3908v1) are relevant at the upper endpoint. For [the open question on constant friction](https://arxiv.org/abs/0912.3694v1) the solution class is the one used in that paper's Theorem 5.1. The data depend on the prescribed mass.
* The article's [bibliography](paper/refs.tex) also records the references for quasi-analyticity, spectral theory and Laplace operators. The formal proofs include the odd periodic criterion, the multiplication model, existence of both variational Laplacians and passage to smooth representatives.

The development in [Weights](Weights), [Damping](Damping) and [Unified](Unified) treats arbitrary monotone weights and damping together. The starting scale for the construction may depend on the fixed waiting family. The initial mark has only an outgoing half. Energy transfer is controlled at every time near the terminal time. These are essential to the quantifiers and the full left limit. The formal proofs do not assume any of the cited estimates as axioms.

## Licences

Original mathematical text and formalization are distributed under [CC BY 4.0](LICENSE). Adapted work by Jianuo Xu retains its attribution. TeX packages, Lean, Mathlib and other external dependencies retain their own licences.
