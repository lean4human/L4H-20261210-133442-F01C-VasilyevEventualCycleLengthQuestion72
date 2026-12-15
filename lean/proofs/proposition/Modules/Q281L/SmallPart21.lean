import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart20

/-! Explicit plain cycles for lengths 589 to 608, part 21 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart21 : List SmallW := [
  { l := 589, y := 20, m := 403, w := 9777798490593033089790875987813378529807821861410223800330162074166251914250184647273869180959379097264703748776199533567, j := 0, a0 := 371 },
  { l := 590, y := 52, m := 189, w := 343162208256534807196142141608140978005420304935036124059, j := 0, a0 := 372 },
  { l := 591, y := 48, m := 273, w := 192522282737707413670464257296101963739861328964963181426872208959875389737331583, j := 0, a0 := 372 },
  { l := 592, y := 11, m := 185, w := 19423051386013386645169567577625137952378635632313057271, j := 0, a0 := 373 },
  { l := 593, y := 104, m := 339, w := 419680568161134068575963973332391629088196401704072935232959837942194394390848562572311116259423663071, j := 1, a0 := 374 },
  { l := 594, y := 25, m := 215, w := 6354616461324104153982496885234241414790380143063067309360738032, j := 0, a0 := 374 },
  { l := 595, y := 2, m := 0, w := 0, j := 0, a0 := 375 },
  { l := 596, y := 43, m := 0, w := 0, j := 0, a0 := 376 },
  { l := 597, y := 11, m := 376, w := 76886434847159577138343311829504232982131852804229660254335383062256799914020956997319698041577310026749181672951, j := 0, a0 := 376 },
  { l := 598, y := 4, m := 0, w := 0, j := 0, a0 := 377 },
  { l := 599, y := 25, m := 198, w := 159113636954221663397229097595905130105885783099908565167600, j := 0, a0 := 377 },
  { l := 600, y := 20, m := 280, w := 673355777870551597820152893062039152282059803926549266254210391381475227651800904703, j := 0, a0 := 378 },
  { l := 601, y := 18, m := 4, w := 6, j := 0, a0 := 379 },
  { l := 602, y := 16, m := 197, w := 45403471912114475625181400444781502617356666574320651107327, j := 0, a0 := 379 },
  { l := 603, y := 7, m := 7, w := 60, j := 0, a0 := 380 },
  { l := 604, y := 17, m := 0, w := 0, j := 0, a0 := 381 },
  { l := 605, y := 74, m := 285, w := 110743438805824402256085812413041376889922223386210795491101244710424132750605672407, j := 0, a0 := 381 },
  { l := 606, y := 5, m := 13, w := 1979, j := 0, a0 := 382 },
  { l := 607, y := 103, m := 221, w := 411780716957432282324621288359543913108367400269986859093017089967, j := 0, a0 := 382 },
  { l := 608, y := 4, m := 16, w := 40381, j := 0, a0 := 383 }
]

theorem smallPart21_c0 : ((smallPart21.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c1 : ((smallPart21.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c2 : ((smallPart21.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c3 : ((smallPart21.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c4 : ((smallPart21.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c5 : ((smallPart21.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c6 : ((smallPart21.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c7 : ((smallPart21.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c8 : ((smallPart21.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c9 : ((smallPart21.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c10 : ((smallPart21.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c11 : ((smallPart21.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c12 : ((smallPart21.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c13 : ((smallPart21.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c14 : ((smallPart21.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c15 : ((smallPart21.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c16 : ((smallPart21.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c17 : ((smallPart21.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c18 : ((smallPart21.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_c19 : ((smallPart21.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart21_ok : smallPart21.all smallOK = true := by
  have h20 : (smallPart21.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart21 smallOK 19 1 smallPart21_c19 h20
  have h18 := list_all_chunk smallPart21 smallOK 18 1 smallPart21_c18 h19
  have h17 := list_all_chunk smallPart21 smallOK 17 1 smallPart21_c17 h18
  have h16 := list_all_chunk smallPart21 smallOK 16 1 smallPart21_c16 h17
  have h15 := list_all_chunk smallPart21 smallOK 15 1 smallPart21_c15 h16
  have h14 := list_all_chunk smallPart21 smallOK 14 1 smallPart21_c14 h15
  have h13 := list_all_chunk smallPart21 smallOK 13 1 smallPart21_c13 h14
  have h12 := list_all_chunk smallPart21 smallOK 12 1 smallPart21_c12 h13
  have h11 := list_all_chunk smallPart21 smallOK 11 1 smallPart21_c11 h12
  have h10 := list_all_chunk smallPart21 smallOK 10 1 smallPart21_c10 h11
  have h9 := list_all_chunk smallPart21 smallOK 9 1 smallPart21_c9 h10
  have h8 := list_all_chunk smallPart21 smallOK 8 1 smallPart21_c8 h9
  have h7 := list_all_chunk smallPart21 smallOK 7 1 smallPart21_c7 h8
  have h6 := list_all_chunk smallPart21 smallOK 6 1 smallPart21_c6 h7
  have h5 := list_all_chunk smallPart21 smallOK 5 1 smallPart21_c5 h6
  have h4 := list_all_chunk smallPart21 smallOK 4 1 smallPart21_c4 h5
  have h3 := list_all_chunk smallPart21 smallOK 3 1 smallPart21_c3 h4
  have h2 := list_all_chunk smallPart21 smallOK 2 1 smallPart21_c2 h3
  have h1 := list_all_chunk smallPart21 smallOK 1 1 smallPart21_c1 h2
  have h0 := list_all_chunk smallPart21 smallOK 0 1 smallPart21_c0 h1
  simpa using h0

end Q281L
