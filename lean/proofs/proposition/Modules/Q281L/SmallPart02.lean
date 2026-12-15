import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart01

/-! Explicit plain cycles for lengths 209 to 228, part 2 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart02 : List SmallW := [
  { l := 209, y := 25, m := 92, w := 2108082657953049320689167856, j := 0, a0 := 131 },
  { l := 210, y := 5, m := 175, w := 17947318593480343251564794785290547430379632352754619, j := 0, a0 := 132 },
  { l := 211, y := 33, m := 63, w := 414239209780372459, j := 0, a0 := 133 },
  { l := 212, y := 36, m := 168, w := 134912903941266457186208929627934662830618386079487, j := 0, a0 := 133 },
  { l := 213, y := 11, m := 64, w := 3162471916008716127, j := 0, a0 := 134 },
  { l := 214, y := 81, m := 0, w := 0, j := 0, a0 := 135 },
  { l := 215, y := 36, m := 66, w := 34445144044957835007, j := 0, a0 := 135 },
  { l := 216, y := 19, m := 62, w := 12329897355394541, j := 0, a0 := 136 },
  { l := 217, y := 49, m := 191, w := 1233636271415948220750829319823106198602616254383387433952, j := 0, a0 := 136 },
  { l := 218, y := 38, m := 74, w := 3238371241992925314776, j := 0, a0 := 137 },
  { l := 219, y := 17, m := 84, w := 6020984918415930911743739, j := 0, a0 := 138 },
  { l := 220, y := 50, m := 178, w := 2571863879038272259523855469508984988654797106045019, j := 0, a0 := 138 },
  { l := 221, y := 11, m := 79, w := 257334308832159340904439, j := 0, a0 := 139 },
  { l := 222, y := 63, m := 87, w := 64771309320200598861766015, j := 0, a0 := 140 },
  { l := 223, y := 71, m := 75, w := 17635913751018411523975, j := 0, a0 := 140 },
  { l := 224, y := 17, m := 201, w := 387855008625738778929595757155410242601951913028751666831099, j := 0, a0 := 141 },
  { l := 225, y := 195, m := 171, w := 1404499961731414441295922545075339197110845638043577, j := 0, a0 := 141 },
  { l := 226, y := 21, m := 153, w := 122654098591918437181966764782608187475886062, j := 0, a0 := 142 },
  { l := 227, y := 34, m := 170, w := 584133165499523680993757069261793146680343407673335, j := 0, a0 := 143 },
  { l := 228, y := 19, m := 90, w := 577717118549439577069469165, j := 0, a0 := 143 }
]

theorem smallPart02_c0 : ((smallPart02.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c1 : ((smallPart02.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c2 : ((smallPart02.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c3 : ((smallPart02.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c4 : ((smallPart02.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c5 : ((smallPart02.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c6 : ((smallPart02.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c7 : ((smallPart02.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c8 : ((smallPart02.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c9 : ((smallPart02.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c10 : ((smallPart02.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c11 : ((smallPart02.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c12 : ((smallPart02.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c13 : ((smallPart02.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c14 : ((smallPart02.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c15 : ((smallPart02.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c16 : ((smallPart02.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c17 : ((smallPart02.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c18 : ((smallPart02.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_c19 : ((smallPart02.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart02_ok : smallPart02.all smallOK = true := by
  have h20 : (smallPart02.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart02 smallOK 19 1 smallPart02_c19 h20
  have h18 := list_all_chunk smallPart02 smallOK 18 1 smallPart02_c18 h19
  have h17 := list_all_chunk smallPart02 smallOK 17 1 smallPart02_c17 h18
  have h16 := list_all_chunk smallPart02 smallOK 16 1 smallPart02_c16 h17
  have h15 := list_all_chunk smallPart02 smallOK 15 1 smallPart02_c15 h16
  have h14 := list_all_chunk smallPart02 smallOK 14 1 smallPart02_c14 h15
  have h13 := list_all_chunk smallPart02 smallOK 13 1 smallPart02_c13 h14
  have h12 := list_all_chunk smallPart02 smallOK 12 1 smallPart02_c12 h13
  have h11 := list_all_chunk smallPart02 smallOK 11 1 smallPart02_c11 h12
  have h10 := list_all_chunk smallPart02 smallOK 10 1 smallPart02_c10 h11
  have h9 := list_all_chunk smallPart02 smallOK 9 1 smallPart02_c9 h10
  have h8 := list_all_chunk smallPart02 smallOK 8 1 smallPart02_c8 h9
  have h7 := list_all_chunk smallPart02 smallOK 7 1 smallPart02_c7 h8
  have h6 := list_all_chunk smallPart02 smallOK 6 1 smallPart02_c6 h7
  have h5 := list_all_chunk smallPart02 smallOK 5 1 smallPart02_c5 h6
  have h4 := list_all_chunk smallPart02 smallOK 4 1 smallPart02_c4 h5
  have h3 := list_all_chunk smallPart02 smallOK 3 1 smallPart02_c3 h4
  have h2 := list_all_chunk smallPart02 smallOK 2 1 smallPart02_c2 h3
  have h1 := list_all_chunk smallPart02 smallOK 1 1 smallPart02_c1 h2
  have h0 := list_all_chunk smallPart02 smallOK 0 1 smallPart02_c0 h1
  simpa using h0

end Q281L
