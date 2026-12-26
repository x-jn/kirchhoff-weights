module

public import Unified.RetimingCapsFirst
public import Unified.RetimingCapsHistory

@[expose] public section

/-!
# Physical estimates needed by the finite signed decision

`TrialData.first_caps` and `TrialData.history_caps` give the two
remaining estimates for `TrialData.fixed_point` from the measurements
of one family of actual stopped runs. Both take the leading coefficient
from the primary compact set and use the passive radius of the chosen
secondary constants.
-/
