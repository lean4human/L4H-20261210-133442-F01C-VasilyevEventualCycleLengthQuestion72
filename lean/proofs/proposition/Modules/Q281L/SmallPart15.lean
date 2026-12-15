import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart14

/-! Explicit plain cycles for lengths 469 to 488, part 15 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart15 : List SmallW := [
  { l := 469, y := 25, m := 192, w := 2186093569554644301334362015713469703326896988307702345200, j := 0, a0 := 295 },
  { l := 470, y := 82, m := 334, w := 8475345706732002048094963405224057255699402537924898218884204580509161388458088173293967178572004911, j := 0, a0 := 296 },
  { l := 471, y := 51, m := 152, w := 323905185034276635126986629686611351965687803, j := 0, a0 := 297 },
  { l := 472, y := 107, m := 174, w := 10592460582934699627820313685527692690595508052230083, j := 0, a0 := 297 },
  { l := 473, y := 12, m := 186, w := 19819175268187792434118081276303835909428010901946482414, j := 0, a0 := 298 },
  { l := 474, y := 29, m := 239, w := 110427941548649020598956096650927792651137505671298123781590660346281975, j := 0, a0 := 299 },
  { l := 475, y := 18, m := 238, w := 103068259511078751776019820786889380502890628051175283611407784802497759, j := 0, a0 := 299 },
  { l := 476, y := 36, m := 285, w := 1183662627639147448237400421109764521060895158834964509444194730411091852456411739855, j := 0, a0 := 300 },
  { l := 477, y := 23, m := 215, w := 21233835655470639643145574320462806337558373637910297455668201405, j := 0, a0 := 300 },
  { l := 478, y := 45, m := 155, w := 21320470644940525086098630784001697726181933055, j := 0, a0 := 301 },
  { l := 479, y := 12, m := 154, w := 158456325028528675187087900671, j := 0, a0 := 302 },
  { l := 480, y := 22, m := 269, w := 397046970837010418970517418727497169566341607822631196884871327603085329202381167, j := 0, a0 := 302 },
  { l := 481, y := 12, m := 305, w := 13167063220245748209803942674811455633245793220541991974524815764692602708793136958047502062, j := 0, a0 := 303 },
  { l := 482, y := 59, m := 167, w := 70152078591883341371851086604088492076108844030837, j := 0, a0 := 304 },
  { l := 483, y := 56, m := 258, w := 110731824466376139185547073031390250186262728081236504609387159002322231455734, j := 0, a0 := 304 },
  { l := 484, y := 71, m := 294, w := 606035265351243493497549015608199434783178321323501828835427701970479028457682810806151, j := 0, a0 := 305 },
  { l := 485, y := 74, m := 215, w := 23293067155391298869796668950426966327524328370602429486362115319, j := 1, a0 := 306 },
  { l := 486, y := 45, m := 163, w := 5458050938579086233251194777448719509958007193599, j := 0, a0 := 306 },
  { l := 487, y := 40, m := 283, w := 7221421533783710443965558718464108150712730222927011768070435337042821935555451485759, j := 0, a0 := 307 },
  { l := 488, y := 25, m := 187, w := 28339848015472788765809401485834372791712304273190481392, j := 0, a0 := 307 }
]

theorem smallPart15_c0 : ((smallPart15.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c1 : ((smallPart15.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c2 : ((smallPart15.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c3 : ((smallPart15.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c4 : ((smallPart15.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c5 : ((smallPart15.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c6 : ((smallPart15.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c7 : ((smallPart15.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c8 : ((smallPart15.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c9 : ((smallPart15.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c10 : ((smallPart15.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c11 : ((smallPart15.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c12 : ((smallPart15.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c13 : ((smallPart15.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c14 : ((smallPart15.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c15 : ((smallPart15.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c16 : ((smallPart15.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c17 : ((smallPart15.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c18 : ((smallPart15.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_c19 : ((smallPart15.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart15_ok : smallPart15.all smallOK = true := by
  have h20 : (smallPart15.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart15 smallOK 19 1 smallPart15_c19 h20
  have h18 := list_all_chunk smallPart15 smallOK 18 1 smallPart15_c18 h19
  have h17 := list_all_chunk smallPart15 smallOK 17 1 smallPart15_c17 h18
  have h16 := list_all_chunk smallPart15 smallOK 16 1 smallPart15_c16 h17
  have h15 := list_all_chunk smallPart15 smallOK 15 1 smallPart15_c15 h16
  have h14 := list_all_chunk smallPart15 smallOK 14 1 smallPart15_c14 h15
  have h13 := list_all_chunk smallPart15 smallOK 13 1 smallPart15_c13 h14
  have h12 := list_all_chunk smallPart15 smallOK 12 1 smallPart15_c12 h13
  have h11 := list_all_chunk smallPart15 smallOK 11 1 smallPart15_c11 h12
  have h10 := list_all_chunk smallPart15 smallOK 10 1 smallPart15_c10 h11
  have h9 := list_all_chunk smallPart15 smallOK 9 1 smallPart15_c9 h10
  have h8 := list_all_chunk smallPart15 smallOK 8 1 smallPart15_c8 h9
  have h7 := list_all_chunk smallPart15 smallOK 7 1 smallPart15_c7 h8
  have h6 := list_all_chunk smallPart15 smallOK 6 1 smallPart15_c6 h7
  have h5 := list_all_chunk smallPart15 smallOK 5 1 smallPart15_c5 h6
  have h4 := list_all_chunk smallPart15 smallOK 4 1 smallPart15_c4 h5
  have h3 := list_all_chunk smallPart15 smallOK 3 1 smallPart15_c3 h4
  have h2 := list_all_chunk smallPart15 smallOK 2 1 smallPart15_c2 h3
  have h1 := list_all_chunk smallPart15 smallOK 1 1 smallPart15_c1 h2
  have h0 := list_all_chunk smallPart15 smallOK 0 1 smallPart15_c0 h1
  simpa using h0

end Q281L
