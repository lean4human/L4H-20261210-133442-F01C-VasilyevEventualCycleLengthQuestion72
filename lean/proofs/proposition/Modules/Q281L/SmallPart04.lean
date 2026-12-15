import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart03

/-! Explicit plain cycles for lengths 249 to 268, part 4 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart04 : List SmallW := [
  { l := 249, y := 36, m := 110, w := 649037108525779273180940605548239, j := 0, a0 := 157 },
  { l := 250, y := 24, m := 103, w := 3779389688093236532213534685135, j := 0, a0 := 157 },
  { l := 251, y := 21, m := 133, w := 1105917692651506331284496069345723497934, j := 0, a0 := 158 },
  { l := 252, y := 55, m := 227, w := 99698781046480357198723765548271869524319102787684634839996439631855, j := 0, a0 := 158 },
  { l := 253, y := 27, m := 133, w := 5110092414670581608768056847564004766695, j := 0, a0 := 159 },
  { l := 254, y := 8, m := 103, w := 4119864455464112037733902835133, j := 0, a0 := 160 },
  { l := 255, y := 25, m := 147, w := 21932197113710656507926323639881661350342128, j := 0, a0 := 160 },
  { l := 256, y := 13, m := 109, w := 263671325149703170414969781448568, j := 0, a0 := 161 },
  { l := 257, y := 24, m := 112, w := 850886944542471010273512652691421, j := 0, a0 := 162 },
  { l := 258, y := 34, m := 121, w := 990744330395513397500584836500181919, j := 0, a0 := 162 },
  { l := 259, y := 5, m := 116, w := 15161890049966748258233719585700795, j := 0, a0 := 163 },
  { l := 260, y := 45, m := 136, w := 77371252455336267181195263, j := 0, a0 := 164 },
  { l := 261, y := 49, m := 123, w := 1940721926395743777053916106969701856, j := 0, a0 := 164 },
  { l := 262, y := 5, m := 32, w := 4137082743, j := 0, a0 := 165 },
  { l := 263, y := 25, m := 202, w := 2971255214407454645595662759192939684519741022219796026945008, j := 0, a0 := 165 },
  { l := 264, y := 77, m := 118, w := 134999718476648023252464528101666867, j := 0, a0 := 166 },
  { l := 265, y := 47, m := 128, w := 134774492857685131466449532222814502671, j := 0, a0 := 167 },
  { l := 266, y := 50, m := 240, w := 748707932457068615679024515020027403369181510433007486663190752928850011, j := 0, a0 := 167 },
  { l := 267, y := 11, m := 168, w := 92154331040867836347553100235450132638549813706743, j := 0, a0 := 168 },
  { l := 268, y := 45, m := 144, w := 10453474311811229752337372850976453818318847, j := 0, a0 := 169 }
]

theorem smallPart04_c0 : ((smallPart04.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c1 : ((smallPart04.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c2 : ((smallPart04.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c3 : ((smallPart04.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c4 : ((smallPart04.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c5 : ((smallPart04.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c6 : ((smallPart04.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c7 : ((smallPart04.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c8 : ((smallPart04.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c9 : ((smallPart04.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c10 : ((smallPart04.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c11 : ((smallPart04.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c12 : ((smallPart04.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c13 : ((smallPart04.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c14 : ((smallPart04.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c15 : ((smallPart04.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c16 : ((smallPart04.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c17 : ((smallPart04.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c18 : ((smallPart04.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_c19 : ((smallPart04.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart04_ok : smallPart04.all smallOK = true := by
  have h20 : (smallPart04.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart04 smallOK 19 1 smallPart04_c19 h20
  have h18 := list_all_chunk smallPart04 smallOK 18 1 smallPart04_c18 h19
  have h17 := list_all_chunk smallPart04 smallOK 17 1 smallPart04_c17 h18
  have h16 := list_all_chunk smallPart04 smallOK 16 1 smallPart04_c16 h17
  have h15 := list_all_chunk smallPart04 smallOK 15 1 smallPart04_c15 h16
  have h14 := list_all_chunk smallPart04 smallOK 14 1 smallPart04_c14 h15
  have h13 := list_all_chunk smallPart04 smallOK 13 1 smallPart04_c13 h14
  have h12 := list_all_chunk smallPart04 smallOK 12 1 smallPart04_c12 h13
  have h11 := list_all_chunk smallPart04 smallOK 11 1 smallPart04_c11 h12
  have h10 := list_all_chunk smallPart04 smallOK 10 1 smallPart04_c10 h11
  have h9 := list_all_chunk smallPart04 smallOK 9 1 smallPart04_c9 h10
  have h8 := list_all_chunk smallPart04 smallOK 8 1 smallPart04_c8 h9
  have h7 := list_all_chunk smallPart04 smallOK 7 1 smallPart04_c7 h8
  have h6 := list_all_chunk smallPart04 smallOK 6 1 smallPart04_c6 h7
  have h5 := list_all_chunk smallPart04 smallOK 5 1 smallPart04_c5 h6
  have h4 := list_all_chunk smallPart04 smallOK 4 1 smallPart04_c4 h5
  have h3 := list_all_chunk smallPart04 smallOK 3 1 smallPart04_c3 h4
  have h2 := list_all_chunk smallPart04 smallOK 2 1 smallPart04_c2 h3
  have h1 := list_all_chunk smallPart04 smallOK 1 1 smallPart04_c1 h2
  have h0 := list_all_chunk smallPart04 smallOK 0 1 smallPart04_c0 h1
  simpa using h0

end Q281L
