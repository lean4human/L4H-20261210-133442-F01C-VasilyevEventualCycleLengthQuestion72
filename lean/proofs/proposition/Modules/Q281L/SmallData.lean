import Q281L.Small
import Q281L.SmallTab0
import Q281L.SmallTab1
import Q281L.SmallTab2
import Q281L.SmallTab3
import Q281L.SmallTab4
import Q281L.SmallTab5
import Q281L.SmallTab6
import Q281L.SmallTab7
import Q281L.SmallTab8
import Q281L.SmallTab9

/-! Explicit plain cycles for every length in [169, 725] (round5/gen_small.py from the T4516 witnesses):
the ten parts `Q281L.SmallTab0` to `Q281L.SmallTab9`, each checked by `decide +kernel`. -/

namespace Q281L

def smallTab : List SmallW := smallTab0 ++ smallTab1 ++ smallTab2 ++ smallTab3 ++ smallTab4 ++ smallTab5 ++ smallTab6 ++ smallTab7 ++ smallTab8 ++ smallTab9

theorem smallTab_ok : smallTab.all smallOK = true := by
  simp only [smallTab, List.all_append, smallTab0_ok, smallTab1_ok, smallTab2_ok, smallTab3_ok, smallTab4_ok, smallTab5_ok, smallTab6_ok, smallTab7_ok, smallTab8_ok, smallTab9_ok, Bool.and_self]

theorem smallTab_lengths : smallTab.map SmallW.l = List.range' 169 557 := by
  decide +kernel

theorem cycle_small (h512 : T512Int) (l : Nat) (h1 : 169 ≤ l) (h2 : l ≤ 725) : ∃ c, Q281Gaps.IsCycle c l := by
  have hl : l ∈ smallTab.map SmallW.l := by
    rw [smallTab_lengths]
    exact List.mem_range'_1.2 ⟨h1, by omega⟩
  obtain ⟨d, hd, hdl⟩ := List.mem_map.1 hl
  have := small_sound h512 d (List.all_eq_true.1 smallTab_ok d hd)
  rwa [hdl] at this

end Q281L
