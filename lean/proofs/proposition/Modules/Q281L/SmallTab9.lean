import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles, part 9 of the table for lengths 169 to 725 (round5/gen_small.py from the T4516
witnesses), checked by `decide +kernel` one cycle at a time to keep the kernel's memory small. -/

namespace Q281L

def smallTab9 : List SmallW := [
  { l := 709, y := 2, m := 0, w := 0, j := 0, a0 := 447 },
  { l := 710, y := 54, m := 427, w := 86600635296814229886437309366141110682847396851959608745775848294735712558281712239086318770025301161605439441210068738544212839, j := 0, a0 := 447 },
  { l := 711, y := 25, m := 19, w := 323048, j := 0, a0 := 448 },
  { l := 712, y := 11, m := 96, w := 6163056540036065102728510967, j := 0, a0 := 449 },
  { l := 713, y := 25, m := 92, w := 2108082657953049320689167856, j := 0, a0 := 449 },
  { l := 714, y := 77, m := 104, w := 349099091083088923539980416743, j := 0, a0 := 450 },
  { l := 715, y := 51, m := 83, w := 2417856250915276502018511, j := 0, a0 := 451 },
  { l := 716, y := 62, m := 106, w := 9423042257539619855229420305469, j := 0, a0 := 451 },
  { l := 717, y := 5, m := 103, w := 788871237124616333149249403835, j := 0, a0 := 452 },
  { l := 718, y := 128, m := 1, w := 0, j := 0, a0 := 453 },
  { l := 719, y := 25, m := 109, w := 50487759175975445321551961845488, j := 0, a0 := 453 },
  { l := 720, y := 5, m := 99, w := 9444732965739234835323, j := 0, a0 := 454 },
  { l := 721, y := 73, m := 110, w := 562675769284622381826557816666036, j := 0, a0 := 454 },
  { l := 722, y := 13, m := 37, w := 132386647796, j := 0, a0 := 455 },
  { l := 723, y := 47, m := 117, w := 24004784989284850826091486894571279, j := 0, a0 := 456 },
  { l := 724, y := 23, m := 87, w := 72214639818679947133683645, j := 0, a0 := 456 },
  { l := 725, y := 5, m := 131, w := 634804606627083853301882592944717757371, j := 0, a0 := 457 }
]

theorem smallTab9_c0 : ((smallTab9.drop 0).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c1 : ((smallTab9.drop 1).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c2 : ((smallTab9.drop 2).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c3 : ((smallTab9.drop 3).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c4 : ((smallTab9.drop 4).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c5 : ((smallTab9.drop 5).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c6 : ((smallTab9.drop 6).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c7 : ((smallTab9.drop 7).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c8 : ((smallTab9.drop 8).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c9 : ((smallTab9.drop 9).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c10 : ((smallTab9.drop 10).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c11 : ((smallTab9.drop 11).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c12 : ((smallTab9.drop 12).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c13 : ((smallTab9.drop 13).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c14 : ((smallTab9.drop 14).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c15 : ((smallTab9.drop 15).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_c16 : ((smallTab9.drop 16).take 1).all smallOK = true := by decide +kernel

theorem smallTab9_ok : smallTab9.all smallOK = true := by
  have h17 : (smallTab9.drop 17).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h16 := list_all_chunk smallTab9 smallOK 16 1 smallTab9_c16 h17
  have h15 := list_all_chunk smallTab9 smallOK 15 1 smallTab9_c15 h16
  have h14 := list_all_chunk smallTab9 smallOK 14 1 smallTab9_c14 h15
  have h13 := list_all_chunk smallTab9 smallOK 13 1 smallTab9_c13 h14
  have h12 := list_all_chunk smallTab9 smallOK 12 1 smallTab9_c12 h13
  have h11 := list_all_chunk smallTab9 smallOK 11 1 smallTab9_c11 h12
  have h10 := list_all_chunk smallTab9 smallOK 10 1 smallTab9_c10 h11
  have h9 := list_all_chunk smallTab9 smallOK 9 1 smallTab9_c9 h10
  have h8 := list_all_chunk smallTab9 smallOK 8 1 smallTab9_c8 h9
  have h7 := list_all_chunk smallTab9 smallOK 7 1 smallTab9_c7 h8
  have h6 := list_all_chunk smallTab9 smallOK 6 1 smallTab9_c6 h7
  have h5 := list_all_chunk smallTab9 smallOK 5 1 smallTab9_c5 h6
  have h4 := list_all_chunk smallTab9 smallOK 4 1 smallTab9_c4 h5
  have h3 := list_all_chunk smallTab9 smallOK 3 1 smallTab9_c3 h4
  have h2 := list_all_chunk smallTab9 smallOK 2 1 smallTab9_c2 h3
  have h1 := list_all_chunk smallTab9 smallOK 1 1 smallTab9_c1 h2
  have h0 := list_all_chunk smallTab9 smallOK 0 1 smallTab9_c0 h1
  simpa using h0

end Q281L
