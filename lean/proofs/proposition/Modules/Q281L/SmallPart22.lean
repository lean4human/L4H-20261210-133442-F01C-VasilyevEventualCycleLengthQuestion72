import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart21

/-! Explicit plain cycles for lengths 609 to 628, part 22 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart22 : List SmallW := [
  { l := 609, y := 7, m := 0, w := 0, j := 0, a0 := 384 },
  { l := 610, y := 71, m := 207, w := 82944670529182186106037399689307837256087397023087099436203911, j := 0, a0 := 384 },
  { l := 611, y := 7, m := 19, w := 243644, j := 0, a0 := 385 },
  { l := 612, y := 11, m := 0, w := 0, j := 0, a0 := 386 },
  { l := 613, y := 75, m := 244, w := 13137480318611617589047145994312114654311100008394276941624328253492680954, j := 0, a0 := 386 },
  { l := 614, y := 2, m := 0, w := 0, j := 0, a0 := 387 },
  { l := 615, y := 67, m := 0, w := 0, j := 0, a0 := 388 },
  { l := 616, y := 4, m := 25, w := 8101342, j := 0, a0 := 388 },
  { l := 617, y := 5, m := 0, w := 0, j := 0, a0 := 389 },
  { l := 618, y := 36, m := 323, w := 7189843228880240515867600355901798483212882010399517264334264164254127424043089828234844318965503, j := 0, a0 := 389 },
  { l := 619, y := 25, m := 13, w := 3560, j := 0, a0 := 390 },
  { l := 620, y := 18, m := 4, w := 6, j := 0, a0 := 391 },
  { l := 621, y := 113, m := 225, w := 21033350907412465177710020916574705906321026975217501976425882155030, j := 0, a0 := 391 },
  { l := 622, y := 2, m := 0, w := 0, j := 0, a0 := 392 },
  { l := 623, y := 19, m := 0, w := 0, j := 0, a0 := 393 },
  { l := 624, y := 30, m := 127, w := 76918047796398534294442759588398685435, j := 0, a0 := 393 },
  { l := 625, y := 2, m := 0, w := 0, j := 0, a0 := 394 },
  { l := 626, y := 71, m := 332, w := 3681199733186683144124211382221720823404995589324552839339143252098113241110061992056240291310337927, j := 0, a0 := 394 },
  { l := 627, y := 25, m := 19, w := 323048, j := 0, a0 := 395 },
  { l := 628, y := 7, m := 0, w := 0, j := 0, a0 := 396 }
]

theorem smallPart22_c0 : ((smallPart22.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c1 : ((smallPart22.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c2 : ((smallPart22.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c3 : ((smallPart22.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c4 : ((smallPart22.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c5 : ((smallPart22.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c6 : ((smallPart22.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c7 : ((smallPart22.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c8 : ((smallPart22.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c9 : ((smallPart22.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c10 : ((smallPart22.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c11 : ((smallPart22.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c12 : ((smallPart22.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c13 : ((smallPart22.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c14 : ((smallPart22.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c15 : ((smallPart22.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c16 : ((smallPart22.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c17 : ((smallPart22.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c18 : ((smallPart22.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_c19 : ((smallPart22.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart22_ok : smallPart22.all smallOK = true := by
  have h20 : (smallPart22.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart22 smallOK 19 1 smallPart22_c19 h20
  have h18 := list_all_chunk smallPart22 smallOK 18 1 smallPart22_c18 h19
  have h17 := list_all_chunk smallPart22 smallOK 17 1 smallPart22_c17 h18
  have h16 := list_all_chunk smallPart22 smallOK 16 1 smallPart22_c16 h17
  have h15 := list_all_chunk smallPart22 smallOK 15 1 smallPart22_c15 h16
  have h14 := list_all_chunk smallPart22 smallOK 14 1 smallPart22_c14 h15
  have h13 := list_all_chunk smallPart22 smallOK 13 1 smallPart22_c13 h14
  have h12 := list_all_chunk smallPart22 smallOK 12 1 smallPart22_c12 h13
  have h11 := list_all_chunk smallPart22 smallOK 11 1 smallPart22_c11 h12
  have h10 := list_all_chunk smallPart22 smallOK 10 1 smallPart22_c10 h11
  have h9 := list_all_chunk smallPart22 smallOK 9 1 smallPart22_c9 h10
  have h8 := list_all_chunk smallPart22 smallOK 8 1 smallPart22_c8 h9
  have h7 := list_all_chunk smallPart22 smallOK 7 1 smallPart22_c7 h8
  have h6 := list_all_chunk smallPart22 smallOK 6 1 smallPart22_c6 h7
  have h5 := list_all_chunk smallPart22 smallOK 5 1 smallPart22_c5 h6
  have h4 := list_all_chunk smallPart22 smallOK 4 1 smallPart22_c4 h5
  have h3 := list_all_chunk smallPart22 smallOK 3 1 smallPart22_c3 h4
  have h2 := list_all_chunk smallPart22 smallOK 2 1 smallPart22_c2 h3
  have h1 := list_all_chunk smallPart22 smallOK 1 1 smallPart22_c1 h2
  have h0 := list_all_chunk smallPart22 smallOK 0 1 smallPart22_c0 h1
  simpa using h0

end Q281L
