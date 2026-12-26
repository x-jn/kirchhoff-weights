module

public import Damping.RegularityKinetic
public import Damping.RegularityCross

@[expose] public section

/-!
# Spectral differentiability for the energy method

The derivatives of the strain, the kinetic energy and the high-frequency
cross term are continuous spectral integrals. They hold at the endpoints
as derivatives within the time interval. The interval may be open at
either end. No spectral gap or countable decomposition of the measure
space is used.
-/
