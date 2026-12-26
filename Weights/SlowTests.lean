module

public import Weights.CutWitness

@[expose] public section

/-! The additional tests at the actual continued cuts of a single chain. -/

noncomputable section

namespace Kirchhoff.Weights

open Slow Slow.Chain Slow.Chain.Pattern Cascade Certificate.Symbolic

/-- The periods here are the actual sign-restoring returns. The datum in
the last test is the point used by the continuation at the nominal cut. -/
structure NominalTests {w : AllRows} {ε : ℝ} {D : Paired w ε}
    (M : Marks w ε D.endpoints)
    (P : CutAssembly.System (dilation ε) 1 (18/5) (1/2000) (1001/2000) M.y M.T) : Prop where
  left : 2 < |Hill.trace (Hill.profile (1/2000) (Pattern.freq ε 0) (M.physical 0))
    (M.T (vertexKey ε 0)) (dilation ε * (18/5))|
  right : 2 < |Hill.trace (Hill.profile (1/2000) (Pattern.freq ε 1) (M.physical 1))
    (M.T (vertexKey ε 1)) (dilation ε * (18/5))|
  elliptic : |Hill.trace (Hill.profile (1/2000) (Pattern.freq ε 2) (M.physical 2))
    (M.T (vertexKey ε 2)) 1| < 2
  free : let e := Factors.Profile.nominal (dilation ε) 1 (18/5) 0
    NoPassiveDecay (1/2000) (Factors.triple e) (CutAssembly.w P e) (dilation ε * (18/5))

end Kirchhoff.Weights
