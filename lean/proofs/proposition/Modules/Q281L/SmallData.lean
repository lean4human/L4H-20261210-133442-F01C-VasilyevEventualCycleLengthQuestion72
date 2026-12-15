import Q281L.Small
import Q281L.SmallPart00
import Q281L.SmallPart01
import Q281L.SmallPart02
import Q281L.SmallPart03
import Q281L.SmallPart04
import Q281L.SmallPart05
import Q281L.SmallPart06
import Q281L.SmallPart07
import Q281L.SmallPart08
import Q281L.SmallPart09
import Q281L.SmallPart10
import Q281L.SmallPart11
import Q281L.SmallPart12
import Q281L.SmallPart13
import Q281L.SmallPart14
import Q281L.SmallPart15
import Q281L.SmallPart16
import Q281L.SmallPart17
import Q281L.SmallPart18
import Q281L.SmallPart19
import Q281L.SmallPart20
import Q281L.SmallPart21
import Q281L.SmallPart22
import Q281L.SmallPart23
import Q281L.SmallPart24
import Q281L.SmallPart25
import Q281L.SmallPart26
import Q281L.SmallPart27

/-! Explicit plain cycles for every length in [169, 725] (round5/gen_small.py from the T4516 witnesses):
the 28 parts `Q281L.SmallPart00` to `Q281L.SmallPart27`, each checked by `decide +kernel`. -/

namespace Q281L

def smallTab : List SmallW := smallPart00 ++ smallPart01 ++ smallPart02 ++ smallPart03 ++ smallPart04 ++ smallPart05 ++ smallPart06 ++ smallPart07 ++ smallPart08 ++ smallPart09 ++ smallPart10 ++ smallPart11 ++ smallPart12 ++ smallPart13 ++ smallPart14 ++ smallPart15 ++ smallPart16 ++ smallPart17 ++ smallPart18 ++ smallPart19 ++ smallPart20 ++ smallPart21 ++ smallPart22 ++ smallPart23 ++ smallPart24 ++ smallPart25 ++ smallPart26 ++ smallPart27

theorem smallTab_ok : smallTab.all smallOK = true := by
  simp only [smallTab, List.all_append, smallPart00_ok, smallPart01_ok, smallPart02_ok, smallPart03_ok, smallPart04_ok, smallPart05_ok, smallPart06_ok, smallPart07_ok, smallPart08_ok, smallPart09_ok, smallPart10_ok, smallPart11_ok, smallPart12_ok, smallPart13_ok, smallPart14_ok, smallPart15_ok, smallPart16_ok, smallPart17_ok, smallPart18_ok, smallPart19_ok, smallPart20_ok, smallPart21_ok, smallPart22_ok, smallPart23_ok, smallPart24_ok, smallPart25_ok, smallPart26_ok, smallPart27_ok, Bool.and_self]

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
