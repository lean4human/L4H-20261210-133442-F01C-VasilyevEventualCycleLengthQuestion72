import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart23

/-! Explicit plain cycles for lengths 649 to 668, part 24 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart24 : List SmallW := [
  { l := 649, y := 11, m := 6, w := 5, j := 0, a0 := 409 },
  { l := 650, y := 23, m := 17, w := 16251, j := 0, a0 := 410 },
  { l := 651, y := 25, m := 56, w := 32630043165126384, j := 0, a0 := 410 },
  { l := 652, y := 5, m := 16, w := 26555, j := 0, a0 := 411 },
  { l := 653, y := 95, m := 336, w := 1775704639074419471783172456470137155428318411399364900616187918160468601074327840155540805962512255, j := 0, a0 := 411 },
  { l := 654, y := 25, m := 22, w := 1699568, j := 0, a0 := 412 },
  { l := 655, y := 14, m := 22, w := 2046781, j := 0, a0 := 413 },
  { l := 656, y := 54, m := 283, w := 6585704620357399814900537600395834332148602473671987106081915803318327327453873164159, j := 0, a0 := 413 },
  { l := 657, y := 43, m := 25, w := 15593228, j := 0, a0 := 414 },
  { l := 658, y := 17, m := 23, w := 1040115, j := 0, a0 := 415 },
  { l := 659, y := 7, m := 68, w := 137781432234031430524, j := 0, a0 := 415 },
  { l := 660, y := 5, m := 54, w := 8771696188155835, j := 0, a0 := 416 },
  { l := 661, y := 63, m := 30, w := 414952958, j := 0, a0 := 417 },
  { l := 662, y := 19, m := 29, w := 255556111, j := 0, a0 := 417 },
  { l := 663, y := 76, m := 27, w := 29031856, j := 0, a0 := 418 },
  { l := 664, y := 54, m := 374, w := 6553523140781490910217973404873264626724097911703456171812130353933178885015526997612888646257586846937568497535, j := 0, a0 := 418 },
  { l := 665, y := 25, m := 35, w := 10334694896, j := 0, a0 := 419 },
  { l := 666, y := 15, m := 22, w := 1785467, j := 0, a0 := 420 },
  { l := 667, y := 4, m := 75, w := 2282500004962161909182, j := 0, a0 := 420 },
  { l := 668, y := 62, m := 37, w := 59986543099, j := 0, a0 := 421 }
]

theorem smallPart24_c0 : ((smallPart24.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c1 : ((smallPart24.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c2 : ((smallPart24.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c3 : ((smallPart24.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c4 : ((smallPart24.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c5 : ((smallPart24.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c6 : ((smallPart24.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c7 : ((smallPart24.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c8 : ((smallPart24.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c9 : ((smallPart24.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c10 : ((smallPart24.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c11 : ((smallPart24.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c12 : ((smallPart24.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c13 : ((smallPart24.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c14 : ((smallPart24.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c15 : ((smallPart24.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c16 : ((smallPart24.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c17 : ((smallPart24.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c18 : ((smallPart24.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_c19 : ((smallPart24.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart24_ok : smallPart24.all smallOK = true := by
  have h20 : (smallPart24.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart24 smallOK 19 1 smallPart24_c19 h20
  have h18 := list_all_chunk smallPart24 smallOK 18 1 smallPart24_c18 h19
  have h17 := list_all_chunk smallPart24 smallOK 17 1 smallPart24_c17 h18
  have h16 := list_all_chunk smallPart24 smallOK 16 1 smallPart24_c16 h17
  have h15 := list_all_chunk smallPart24 smallOK 15 1 smallPart24_c15 h16
  have h14 := list_all_chunk smallPart24 smallOK 14 1 smallPart24_c14 h15
  have h13 := list_all_chunk smallPart24 smallOK 13 1 smallPart24_c13 h14
  have h12 := list_all_chunk smallPart24 smallOK 12 1 smallPart24_c12 h13
  have h11 := list_all_chunk smallPart24 smallOK 11 1 smallPart24_c11 h12
  have h10 := list_all_chunk smallPart24 smallOK 10 1 smallPart24_c10 h11
  have h9 := list_all_chunk smallPart24 smallOK 9 1 smallPart24_c9 h10
  have h8 := list_all_chunk smallPart24 smallOK 8 1 smallPart24_c8 h9
  have h7 := list_all_chunk smallPart24 smallOK 7 1 smallPart24_c7 h8
  have h6 := list_all_chunk smallPart24 smallOK 6 1 smallPart24_c6 h7
  have h5 := list_all_chunk smallPart24 smallOK 5 1 smallPart24_c5 h6
  have h4 := list_all_chunk smallPart24 smallOK 4 1 smallPart24_c4 h5
  have h3 := list_all_chunk smallPart24 smallOK 3 1 smallPart24_c3 h4
  have h2 := list_all_chunk smallPart24 smallOK 2 1 smallPart24_c2 h3
  have h1 := list_all_chunk smallPart24 smallOK 1 1 smallPart24_c1 h2
  have h0 := list_all_chunk smallPart24 smallOK 0 1 smallPart24_c0 h1
  simpa using h0

end Q281L
