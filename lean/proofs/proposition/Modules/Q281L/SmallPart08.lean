import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart07

/-! Explicit plain cycles for lengths 329 to 348, part 8 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart08 : List SmallW := [
  { l := 329, y := 14, m := 154, w := 245308197183836874363933529565216374951772125, j := 0, a0 := 207 },
  { l := 330, y := 17, m := 108, w := 59226133007682610383725467131643, j := 0, a0 := 208 },
  { l := 331, y := 23, m := 136, w := 40876328762720060805322210801396844824509, j := 0, a0 := 208 },
  { l := 332, y := 95, m := 184, w := 9660968429393748719956992759083788909990849532095618859, j := 0, a0 := 209 },
  { l := 333, y := 28, m := 107, w := 125296503251448117255897956709887, j := 0, a0 := 210 },
  { l := 334, y := 24, m := 103, w := 3779389688093236532213534685135, j := 0, a0 := 210 },
  { l := 335, y := 10, m := 188, w := 22258594827632748590197318104532135772079590890213875439, j := 0, a0 := 211 },
  { l := 336, y := 37, m := 196, w := 18329600355562942029248867020909123380318828912437469150170, j := 0, a0 := 211 },
  { l := 337, y := 27, m := 133, w := 5110092414670581608768056847564004766695, j := 0, a0 := 212 },
  { l := 338, y := 8, m := 103, w := 4119864455464112037733902835133, j := 0, a0 := 213 },
  { l := 339, y := 55, m := 103, w := 612703929652020194837101713391, j := 0, a0 := 213 },
  { l := 340, y := 42, m := 190, w := 725201876025493203424367439199673669901158524866636250287, j := 0, a0 := 214 },
  { l := 341, y := 21, m := 26, w := 64641917, j := 0, a0 := 215 },
  { l := 342, y := 25, m := 228, w := 168242740556981429854078031721548749870849705282520268296071147351792, j := 0, a0 := 215 },
  { l := 343, y := 5, m := 116, w := 15161890049966748258233719585700795, j := 0, a0 := 216 },
  { l := 344, y := 34, m := 132, w := 1361129467683763525260055346760470495231, j := 0, a0 := 217 },
  { l := 345, y := 58, m := 229, w := 423973248778138939279319153860490594379060727424927252325827384180735, j := 0, a0 := 217 },
  { l := 346, y := 5, m := 32, w := 4137082743, j := 0, a0 := 218 },
  { l := 347, y := 25, m := 202, w := 2971255214407454645595662759192939684519741022219796026945008, j := 0, a0 := 218 },
  { l := 348, y := 21, m := 191, w := 41377379603378999260745961463292963823549608134811425533, j := 0, a0 := 219 }
]

theorem smallPart08_c0 : ((smallPart08.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c1 : ((smallPart08.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c2 : ((smallPart08.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c3 : ((smallPart08.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c4 : ((smallPart08.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c5 : ((smallPart08.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c6 : ((smallPart08.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c7 : ((smallPart08.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c8 : ((smallPart08.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c9 : ((smallPart08.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c10 : ((smallPart08.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c11 : ((smallPart08.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c12 : ((smallPart08.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c13 : ((smallPart08.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c14 : ((smallPart08.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c15 : ((smallPart08.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c16 : ((smallPart08.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c17 : ((smallPart08.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c18 : ((smallPart08.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_c19 : ((smallPart08.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart08_ok : smallPart08.all smallOK = true := by
  have h20 : (smallPart08.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart08 smallOK 19 1 smallPart08_c19 h20
  have h18 := list_all_chunk smallPart08 smallOK 18 1 smallPart08_c18 h19
  have h17 := list_all_chunk smallPart08 smallOK 17 1 smallPart08_c17 h18
  have h16 := list_all_chunk smallPart08 smallOK 16 1 smallPart08_c16 h17
  have h15 := list_all_chunk smallPart08 smallOK 15 1 smallPart08_c15 h16
  have h14 := list_all_chunk smallPart08 smallOK 14 1 smallPart08_c14 h15
  have h13 := list_all_chunk smallPart08 smallOK 13 1 smallPart08_c13 h14
  have h12 := list_all_chunk smallPart08 smallOK 12 1 smallPart08_c12 h13
  have h11 := list_all_chunk smallPart08 smallOK 11 1 smallPart08_c11 h12
  have h10 := list_all_chunk smallPart08 smallOK 10 1 smallPart08_c10 h11
  have h9 := list_all_chunk smallPart08 smallOK 9 1 smallPart08_c9 h10
  have h8 := list_all_chunk smallPart08 smallOK 8 1 smallPart08_c8 h9
  have h7 := list_all_chunk smallPart08 smallOK 7 1 smallPart08_c7 h8
  have h6 := list_all_chunk smallPart08 smallOK 6 1 smallPart08_c6 h7
  have h5 := list_all_chunk smallPart08 smallOK 5 1 smallPart08_c5 h6
  have h4 := list_all_chunk smallPart08 smallOK 4 1 smallPart08_c4 h5
  have h3 := list_all_chunk smallPart08 smallOK 3 1 smallPart08_c3 h4
  have h2 := list_all_chunk smallPart08 smallOK 2 1 smallPart08_c2 h3
  have h1 := list_all_chunk smallPart08 smallOK 1 1 smallPart08_c1 h2
  have h0 := list_all_chunk smallPart08 smallOK 0 1 smallPart08_c0 h1
  simpa using h0

end Q281L
