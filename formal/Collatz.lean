import Collatz.Coverage
import Collatz.QuadraticGaps
import Collatz.BlockTailLower
import Collatz.BlockTail
import Collatz.PairPositive
import Collatz.DecideBudget
import Collatz.Gains
import Collatz.TraceApplication
import Collatz.TraceTranslated
import Collatz.CarryAlmost
import Collatz.CarryClocks
import Collatz.CarryExactLimit
import Collatz.TraceCounterexample
import Collatz.PassageApplication
import Collatz.MeanCoverage
import Collatz.MeanLanding
import Collatz.BranchComponents
import Collatz.BranchDefect
import Collatz.Pattern
import Collatz.DeadlineCheck
import Collatz.ClockCoverage
import Collatz.BiasScan
import Collatz.HarmonicExact
import Collatz.PhaseCentral
import Collatz.PhaseDiagonal
import Collatz.PhaseFlight
import Collatz.PhaseGap
import Collatz.PhaseMixedEnergy
import Collatz.PhaseExtraCycles
import Collatz.PhaseAdjacent
import Collatz.ClockAllWidths
import Collatz.IntersectionScan
import Collatz.CutProfile
import Collatz.CutGrid
import Collatz.CutUniform
import Collatz.CutExamples
import Collatz.CutTailGaps
import Collatz.DropPeriod
import Collatz.DropPhase
import Collatz.CutTailChecked
import Collatz.CutTailRecord
import Collatz.BarrierTheorem
import Collatz.StrongTheorem
import Collatz.XStage
import Collatz.YTheorem
import Collatz.ZSlide
import Collatz.SymTheorem
import Collatz.FactorSpeed
import Collatz.FactorTheorem
import Collatz.FactorTightLanding
import Collatz.FactorTightTrace
import Collatz.FactorTightOrders
import Collatz.ForcedDelete
import Collatz.ForcedInterior
import Collatz.ForcedSix
import Collatz.ForcedThree
import Collatz.PowerCutoff
import Collatz.AdditiveCompare
import Collatz.AdditivePairBasis
import Collatz.AdditivePairCompare
import Collatz.StrongEmpiricalTerminal
import Collatz.StrongTransferMoment
import Collatz.PhaseTrioTest
import Collatz.PhasePredCorrection
import Collatz.ModeDiff
import Collatz.SixRows
import Collatz.SixMass

/-!
# Collatz research

`Collatz.failure_positive_density` is unconditional. The main application
`Collatz.conjecture_of_critical_windows` is a conditional implication.
The terminal branch criterion, finite inverse criteria and uniform finite passage bound
are independent of the critical-window estimates.
See formal/README.md for definitions, status and reproduction instructions.
-/
