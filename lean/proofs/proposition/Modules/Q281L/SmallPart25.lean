import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart24

/-! Explicit plain cycles for lengths 669 to 688, part 25 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart25 : List SmallW := [
  { l := 669, y := 36, m := 42, w := 11758706431, j := 0, a0 := 422 },
  { l := 670, y := 25, m := 61, w := 29249734052867568, j := 0, a0 := 422 },
  { l := 671, y := 9, m := 39, w := 128560249597, j := 0, a0 := 423 },
  { l := 672, y := 107, m := 383, w := 3355403848080123346031602383295111488882738130792169559967810741213787589127949822777798986883884465632035070738371, j := 0, a0 := 423 },
  { l := 673, y := 17, m := 43, w := 4193910775539, j := 0, a0 := 424 },
  { l := 674, y := 5, m := 36, w := 29484302199, j := 0, a0 := 425 },
  { l := 675, y := 22, m := 324, w := 6903333241616202837421689497091548451043170436011519888339666607639155288987736189460808761573743, j := 0, a0 := 425 },
  { l := 676, y := 26, m := 40, w := 254307917552, j := 0, a0 := 426 },
  { l := 677, y := 33, m := 79, w := 287834185393336769012715, j := 0, a0 := 427 },
  { l := 678, y := 25, m := 70, w := 551125728936125722096, j := 0, a0 := 427 },
  { l := 679, y := 8, m := 46, w := 31814807574509, j := 0, a0 := 428 },
  { l := 680, y := 53, m := 72, w := 70368744177663, j := 0, a0 := 429 },
  { l := 681, y := 11, m := 44, w := 8387821551079, j := 0, a0 := 429 },
  { l := 682, y := 11, m := 48, w := 68528876469967, j := 0, a0 := 430 },
  { l := 683, y := 242, m := 284, w := 3737229964232217670061269102906626845501362159490076397702261817539246705445693800432, j := 0, a0 := 430 },
  { l := 684, y := 76, m := 50, w := 483070807240758, j := 0, a0 := 431 },
  { l := 685, y := 11, m := 19, w := 114407, j := 0, a0 := 432 },
  { l := 686, y := 29, m := 85, w := 18059175681042853400551158, j := 0, a0 := 432 },
  { l := 687, y := 5, m := 55, w := 8771696188155835, j := 0, a0 := 433 },
  { l := 688, y := 58, m := 58, w := 67212552110243199, j := 0, a0 := 434 }
]

theorem smallPart25_c0 : ((smallPart25.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c1 : ((smallPart25.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c2 : ((smallPart25.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c3 : ((smallPart25.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c4 : ((smallPart25.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c5 : ((smallPart25.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c6 : ((smallPart25.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c7 : ((smallPart25.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c8 : ((smallPart25.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c9 : ((smallPart25.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c10 : ((smallPart25.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c11 : ((smallPart25.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c12 : ((smallPart25.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c13 : ((smallPart25.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c14 : ((smallPart25.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c15 : ((smallPart25.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c16 : ((smallPart25.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c17 : ((smallPart25.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c18 : ((smallPart25.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_c19 : ((smallPart25.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart25_ok : smallPart25.all smallOK = true := by
  have h20 : (smallPart25.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart25 smallOK 19 1 smallPart25_c19 h20
  have h18 := list_all_chunk smallPart25 smallOK 18 1 smallPart25_c18 h19
  have h17 := list_all_chunk smallPart25 smallOK 17 1 smallPart25_c17 h18
  have h16 := list_all_chunk smallPart25 smallOK 16 1 smallPart25_c16 h17
  have h15 := list_all_chunk smallPart25 smallOK 15 1 smallPart25_c15 h16
  have h14 := list_all_chunk smallPart25 smallOK 14 1 smallPart25_c14 h15
  have h13 := list_all_chunk smallPart25 smallOK 13 1 smallPart25_c13 h14
  have h12 := list_all_chunk smallPart25 smallOK 12 1 smallPart25_c12 h13
  have h11 := list_all_chunk smallPart25 smallOK 11 1 smallPart25_c11 h12
  have h10 := list_all_chunk smallPart25 smallOK 10 1 smallPart25_c10 h11
  have h9 := list_all_chunk smallPart25 smallOK 9 1 smallPart25_c9 h10
  have h8 := list_all_chunk smallPart25 smallOK 8 1 smallPart25_c8 h9
  have h7 := list_all_chunk smallPart25 smallOK 7 1 smallPart25_c7 h8
  have h6 := list_all_chunk smallPart25 smallOK 6 1 smallPart25_c6 h7
  have h5 := list_all_chunk smallPart25 smallOK 5 1 smallPart25_c5 h6
  have h4 := list_all_chunk smallPart25 smallOK 4 1 smallPart25_c4 h5
  have h3 := list_all_chunk smallPart25 smallOK 3 1 smallPart25_c3 h4
  have h2 := list_all_chunk smallPart25 smallOK 2 1 smallPart25_c2 h3
  have h1 := list_all_chunk smallPart25 smallOK 1 1 smallPart25_c1 h2
  have h0 := list_all_chunk smallPart25 smallOK 0 1 smallPart25_c0 h1
  simpa using h0

end Q281L
