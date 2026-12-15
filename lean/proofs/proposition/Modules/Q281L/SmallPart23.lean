import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart22

/-! Explicit plain cycles for lengths 629 to 648, part 23 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart23 : List SmallW := [
  { l := 629, y := 85, m := 231, w := 1346134458074397771373441338660781178004545726413920126491256457921980, j := 0, a0 := 396 },
  { l := 630, y := 19, m := 11, w := 527, j := 0, a0 := 397 },
  { l := 631, y := 11, m := 0, w := 0, j := 0, a0 := 398 },
  { l := 632, y := 56, m := 260, w := 573900181415640920879831013066141881599342666743798760767217495033974750015478, j := 0, a0 := 398 },
  { l := 633, y := 5, m := 16, w := 26555, j := 0, a0 := 399 },
  { l := 634, y := 96, m := 0, w := 0, j := 0, a0 := 400 },
  { l := 635, y := 25, m := 22, w := 1699568, j := 0, a0 := 400 },
  { l := 636, y := 5, m := 0, w := 0, j := 0, a0 := 401 },
  { l := 637, y := 36, m := 306, w := 51417112523832884015634616115526167926462093423294008983547201661868801601443639120678067967, j := 0, a0 := 401 },
  { l := 638, y := 50, m := 14, w := 7120, j := 0, a0 := 402 },
  { l := 639, y := 14, m := 2, w := 1, j := 0, a0 := 403 },
  { l := 640, y := 50, m := 281, w := 961126968144018636790774125216224855801111020734989930480622627960967830594511679989, j := 0, a0 := 403 },
  { l := 641, y := 2, m := 0, w := 0, j := 0, a0 := 404 },
  { l := 642, y := 76, m := 7, w := 60, j := 0, a0 := 405 },
  { l := 643, y := 19, m := 29, w := 255556111, j := 0, a0 := 405 },
  { l := 644, y := 3, m := 0, w := 0, j := 0, a0 := 406 },
  { l := 645, y := 71, m := 315, w := 26325561612202436616004923451149397978348591832726532599576167250876826419939143229787170799495, j := 0, a0 := 406 },
  { l := 646, y := 57, m := 23, w := 3914763, j := 0, a0 := 407 },
  { l := 647, y := 8, m := 6, w := 27, j := 0, a0 := 408 },
  { l := 648, y := 22, m := 264, w := 11690897855222120600873180618583812230659098855379399761556488024750433760674159, j := 0, a0 := 408 }
]

theorem smallPart23_c0 : ((smallPart23.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c1 : ((smallPart23.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c2 : ((smallPart23.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c3 : ((smallPart23.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c4 : ((smallPart23.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c5 : ((smallPart23.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c6 : ((smallPart23.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c7 : ((smallPart23.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c8 : ((smallPart23.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c9 : ((smallPart23.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c10 : ((smallPart23.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c11 : ((smallPart23.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c12 : ((smallPart23.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c13 : ((smallPart23.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c14 : ((smallPart23.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c15 : ((smallPart23.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c16 : ((smallPart23.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c17 : ((smallPart23.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c18 : ((smallPart23.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_c19 : ((smallPart23.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart23_ok : smallPart23.all smallOK = true := by
  have h20 : (smallPart23.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart23 smallOK 19 1 smallPart23_c19 h20
  have h18 := list_all_chunk smallPart23 smallOK 18 1 smallPart23_c18 h19
  have h17 := list_all_chunk smallPart23 smallOK 17 1 smallPart23_c17 h18
  have h16 := list_all_chunk smallPart23 smallOK 16 1 smallPart23_c16 h17
  have h15 := list_all_chunk smallPart23 smallOK 15 1 smallPart23_c15 h16
  have h14 := list_all_chunk smallPart23 smallOK 14 1 smallPart23_c14 h15
  have h13 := list_all_chunk smallPart23 smallOK 13 1 smallPart23_c13 h14
  have h12 := list_all_chunk smallPart23 smallOK 12 1 smallPart23_c12 h13
  have h11 := list_all_chunk smallPart23 smallOK 11 1 smallPart23_c11 h12
  have h10 := list_all_chunk smallPart23 smallOK 10 1 smallPart23_c10 h11
  have h9 := list_all_chunk smallPart23 smallOK 9 1 smallPart23_c9 h10
  have h8 := list_all_chunk smallPart23 smallOK 8 1 smallPart23_c8 h9
  have h7 := list_all_chunk smallPart23 smallOK 7 1 smallPart23_c7 h8
  have h6 := list_all_chunk smallPart23 smallOK 6 1 smallPart23_c6 h7
  have h5 := list_all_chunk smallPart23 smallOK 5 1 smallPart23_c5 h6
  have h4 := list_all_chunk smallPart23 smallOK 4 1 smallPart23_c4 h5
  have h3 := list_all_chunk smallPart23 smallOK 3 1 smallPart23_c3 h4
  have h2 := list_all_chunk smallPart23 smallOK 2 1 smallPart23_c2 h3
  have h1 := list_all_chunk smallPart23 smallOK 1 1 smallPart23_c1 h2
  have h0 := list_all_chunk smallPart23 smallOK 0 1 smallPart23_c0 h1
  simpa using h0

end Q281L
