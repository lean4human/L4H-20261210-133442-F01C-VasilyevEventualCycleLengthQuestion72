import Target
import Q72Bridge

/-!
Vasilyev, Question 7.2: every length at least 169 is the least period of a point of some map T_S.
The proof is in the helper module Q72Bridge, which turns the simple cycles of every length l at least 169
built by Q281L.cycle_all (helpers Q281Gaps.Core, Q281L, Q281T512 and the Global4480 chain) into
the set S of up steps of the cycle.
-/

theorem wishpool_solution : wishpool_target_prop := Q72Bridge.target_proved
