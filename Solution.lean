module

public import Damping.ChainReview
public import Damping.ClustersGaussian
public import Damping.ClustersPropagation
public import Damping.ComplexGlobal
public import Damping.CyclicAtoms
public import Damping.DichotomyPropagation
public import Damping.DirectSumResolution
public import Damping.ExtensionActive
public import Damping.GlobalUniformPower
public import Damping.GlueEndpoint
public import Damping.LocalTheory
public import Damping.ModalEvolution
public import Damping.ModalLoss
public import Damping.OsgoodInverse
public import Damping.SparseMoments
public import Damping.SparsePeriods
public import Damping.SparseTracked
public import Damping.SparseTrialBands
public import Damping.SpectralCertifiedRun
public import Damping.SpectralDilationQuantitative
public import Damping.SpectralOperator
public import Damping.SpectralRecenter
public import Damping.TerminalScaleGraph
public import Damping.TerminalUniform
public import Damping.TransferMatrix
public import Damping.TransferSlowODE
public import Damping.TransferUndampedOld
public import Damping.UniquenessKernelFlow
public import Damping.UniquenessUndamped
public import Damping.UniquenessZeroArc
public import Kirchhoff.Certificate.TableDiagnostics
public import Kirchhoff.Corollaries
public import Kirchhoff.Gevrey.Headline
public import Kirchhoff.Gevrey.PowerHeadline
public import Kirchhoff.Gevrey.TwoTimeSine
public import Kirchhoff.SpatialGevrey.Common
public import Unified.Arc
public import Unified.BootstrapEndpointIntegral
public import Unified.BootstrapIdeal
public import Unified.CutEstimate
public import Unified.EdgeFloorTheorem
public import Unified.ForecastAccumulated
public import Unified.ForecastScheduled
public import Unified.ForecastSelected
public import Unified.ForecastTimerChosen
public import Unified.InverseMotion
public import Unified.JoinDomains
public import Unified.JoinEigen
public import Unified.PacketForecastLocal
public import Unified.PacketForecastTiming
public import Unified.PacketForecastTrajectory
public import Unified.PacketPastVariation
public import Unified.RetimingCaps
public import Unified.RetimingHistoryPrepared
public import Unified.SelectCertified
public import Unified.SelectCounts
public import Unified.SelectExtension
public import Unified.SelectInitial
public import Unified.SelectTarget
public import Unified.SelectWindows
public import Unified.SparseExample
public import Unified.StageWeights
public import Unified.TerminalFamilyWaiting
public import Unified.Zero
public import Unified.ZeroModal
public import Unified.ZeroStrongLimit
public import Weights.ClusterAperture
public import Weights.ConeDerivatives
public import Weights.DomainSupport
public import Weights.DomainTime
public import Weights.Factors
public import Weights.GlobalLimitCubic
public import Weights.GlobalLimitGraph
public import Weights.GlobalLimitNodes
public import Weights.LogBreakdown
public import Weights.PhaseAmplitude
public import Weights.PhaseCertifiedKnown
public import Weights.PhaseDiagonal
public import Weights.PhaseIteration
public import Weights.StageWeight
public import Weights.WaitJumps
public import Weights.WaitPrepared

/-!
# Spectral weights and damping in the Kirchhoff equation

The main results are in `Kirchhoff.Registration` in `Unified.Record`.
This entry imports the whole proof library, including the earlier
certificates and the undamped Gevrey comparisons.
-/
