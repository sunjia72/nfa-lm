/-
# NFALM

Root module. Importing `NFALM` must pull in the headline theorem, so that
`import NFALM` and a bare `lake build` both compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import NFALM.Model.Theorem
import NFALM.Analysis.Contamination
import NFALM.Analysis.OnlineTransfer
import NFALM.Analysis.ScheduleTransfer
import NFALM.Analysis.NodeMoment
import NFALM.Analysis.FiniteLaw
import NFALM.Analysis.NodeMixed
import NFALM.Analysis.Splicing
import NFALM.Analysis.BlockStep
import NFALM.Analysis.PathStep
import NFALM.Analysis.FullHistory
import NFALM.Analysis.BatchMoment
import NFALM.Analysis.Integrated
import NFALM.Analysis.PaperEvents
import NFALM.Analysis.ScoreLaw
import NFALM.Analysis.Fallback
import NFALM.Analysis.RunningTime
import NFALM.Analysis.Complexity
import NFALM.Analysis.TimedLoop
import NFALM.Analysis.PreCost
import NFALM.Analysis.Runtime
import NFALM.Analysis.Proportional
import NFALM.Analysis.Guarantees
import NFALM.Analysis.Selection
import NFALM.Analysis.ProductivityTable
import NFALM.Analysis.MainResult
import NFALM.Analysis.Automaton
import NFALM.Analysis.CanonicalScan
import NFALM.Analysis.ExactLoss
import NFALM.Interface.CachedMembership
import NFALM.Interface.Counter
