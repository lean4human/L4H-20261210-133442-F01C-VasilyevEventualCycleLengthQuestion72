import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart13

/-! Explicit plain cycles for lengths 449 to 468, part 14 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart14 : List SmallW := [
  { l := 449, y := 12, m := 158, w := 158424493890361547114382392665951310512660676334, j := 0, a0 := 283 },
  { l := 450, y := 107, m := 251, w := 843667759577737027019479044360024431198385472066409390808106273405287727043, j := 0, a0 := 283 },
  { l := 451, y := 27, m := 228, w := 202391301284557718963913667759313448840191045070391801682618486741615, j := 0, a0 := 284 },
  { l := 452, y := 21, m := 143, w := 9903520314283042199192993774, j := 0, a0 := 285 },
  { l := 453, y := 31, m := 188, w := 181287519583747722483591092002321352235576419191803934718, j := 0, a0 := 285 },
  { l := 454, y := 10, m := 247, w := 98871283530564714400880948204537131721124079647074235071308198547950542575, j := 0, a0 := 286 },
  { l := 455, y := 39, m := 142, w := 2090694862362246538488993230750921340747774, j := 0, a0 := 287 },
  { l := 456, y := 30, m := 236, w := 54268575843601784227752851694142796080519773110390688297705905175134139, j := 0, a0 := 287 },
  { l := 457, y := 5, m := 157, w := 85634861562357594131147758395199109679668001723, j := 0, a0 := 288 },
  { l := 458, y := 37, m := 153, w := 1406994765342540942835981388941709646988082138, j := 0, a0 := 288 },
  { l := 459, y := 41, m := 137, w := 84222014383306149361990624201796132791677, j := 0, a0 := 289 },
  { l := 460, y := 12, m := 147, w := 158456325028528675187087900398, j := 0, a0 := 290 },
  { l := 461, y := 23, m := 140, w := 127988614694480307451946110303929506957245, j := 0, a0 := 290 },
  { l := 462, y := 20, m := 232, w := 391577341294991000754125158178300856410577112197235185483682303259647, j := 0, a0 := 291 },
  { l := 463, y := 17, m := 144, w := 8362779449448986153955972923003685362991099, j := 0, a0 := 292 },
  { l := 464, y := 75, m := 150, w := 322611071454406865833998100219883316820504621, j := 0, a0 := 292 },
  { l := 465, y := 90, m := 159, w := 267135857013824299535926659489109343172928930623, j := 0, a0 := 293 },
  { l := 466, y := 55, m := 278, w := 226718566014254075073081380454420619545559263903667564922902035283334434153286265854, j := 1, a0 := 294 },
  { l := 467, y := 54, m := 147, w := 43115230728924289911836918888239823815966571, j := 0, a0 := 294 },
  { l := 468, y := 82, m := 270, w := 330406951470779812567774926455181897469491504338124561925987862721026022272957999, j := 0, a0 := 295 }
]

theorem smallPart14_c0 : ((smallPart14.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c1 : ((smallPart14.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c2 : ((smallPart14.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c3 : ((smallPart14.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c4 : ((smallPart14.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c5 : ((smallPart14.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c6 : ((smallPart14.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c7 : ((smallPart14.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c8 : ((smallPart14.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c9 : ((smallPart14.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c10 : ((smallPart14.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c11 : ((smallPart14.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c12 : ((smallPart14.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c13 : ((smallPart14.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c14 : ((smallPart14.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c15 : ((smallPart14.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c16 : ((smallPart14.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c17 : ((smallPart14.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c18 : ((smallPart14.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_c19 : ((smallPart14.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart14_ok : smallPart14.all smallOK = true := by
  have h20 : (smallPart14.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart14 smallOK 19 1 smallPart14_c19 h20
  have h18 := list_all_chunk smallPart14 smallOK 18 1 smallPart14_c18 h19
  have h17 := list_all_chunk smallPart14 smallOK 17 1 smallPart14_c17 h18
  have h16 := list_all_chunk smallPart14 smallOK 16 1 smallPart14_c16 h17
  have h15 := list_all_chunk smallPart14 smallOK 15 1 smallPart14_c15 h16
  have h14 := list_all_chunk smallPart14 smallOK 14 1 smallPart14_c14 h15
  have h13 := list_all_chunk smallPart14 smallOK 13 1 smallPart14_c13 h14
  have h12 := list_all_chunk smallPart14 smallOK 12 1 smallPart14_c12 h13
  have h11 := list_all_chunk smallPart14 smallOK 11 1 smallPart14_c11 h12
  have h10 := list_all_chunk smallPart14 smallOK 10 1 smallPart14_c10 h11
  have h9 := list_all_chunk smallPart14 smallOK 9 1 smallPart14_c9 h10
  have h8 := list_all_chunk smallPart14 smallOK 8 1 smallPart14_c8 h9
  have h7 := list_all_chunk smallPart14 smallOK 7 1 smallPart14_c7 h8
  have h6 := list_all_chunk smallPart14 smallOK 6 1 smallPart14_c6 h7
  have h5 := list_all_chunk smallPart14 smallOK 5 1 smallPart14_c5 h6
  have h4 := list_all_chunk smallPart14 smallOK 4 1 smallPart14_c4 h5
  have h3 := list_all_chunk smallPart14 smallOK 3 1 smallPart14_c3 h4
  have h2 := list_all_chunk smallPart14 smallOK 2 1 smallPart14_c2 h3
  have h1 := list_all_chunk smallPart14 smallOK 1 1 smallPart14_c1 h2
  have h0 := list_all_chunk smallPart14 smallOK 0 1 smallPart14_c0 h1
  simpa using h0

end Q281L
