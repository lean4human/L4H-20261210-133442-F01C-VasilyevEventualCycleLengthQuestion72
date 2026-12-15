import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart06

/-! Explicit plain cycles for lengths 309 to 328, part 7 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart07 : List SmallW := [
  { l := 309, y := 103, m := 160, w := 312918818277029589488502650955421670872196962223, j := 0, a0 := 194 },
  { l := 310, y := 23, m := 185, w := 23015587480529875389192130228979401083825305029303074173, j := 0, a0 := 195 },
  { l := 311, y := 34, m := 170, w := 584133165499523680993757069261793146680343407673335, j := 0, a0 := 196 },
  { l := 312, y := 22, m := 272, w := 3242753355933293237700197946301011192968304750965413698718580912181558403233448303, j := 0, a0 := 196 },
  { l := 313, y := 11, m := 177, w := 75295182581539808395436359852484509192054214745079799, j := 0, a0 := 197 },
  { l := 314, y := 51, m := 81, w := 4611686018152606159, j := 0, a0 := 198 },
  { l := 315, y := 41, m := 89, w := 304327018253095532022986875, j := 0, a0 := 198 },
  { l := 316, y := 20, m := 173, w := 4705948911346238024714772490780281824503388421567487, j := 0, a0 := 199 },
  { l := 317, y := 83, m := 266, w := 31089984201825229272721971888639183455457720347791322480897668118198396165508087, j := 1, a0 := 200 },
  { l := 318, y := 17, m := 153, w := 5358320263805538690971240627482704110877927271, j := 0, a0 := 200 },
  { l := 319, y := 26, m := 193, w := 5614452251268966549724195881475128817905293180454798028669, j := 0, a0 := 201 },
  { l := 320, y := 25, m := 190, w := 616818135707974110375414659911553099301308127191693716976, j := 0, a0 := 201 },
  { l := 321, y := 11, m := 207, w := 44590539517088750113493927080735218639480177670379828606615543, j := 0, a0 := 202 },
  { l := 322, y := 95, m := 93, w := 3432696457727603397199738751, j := 0, a0 := 203 },
  { l := 323, y := 36, m := 181, w := 1206002375846021293432028120185840458784704688405061375, j := 0, a0 := 203 },
  { l := 324, y := 20, m := 199, w := 376501653429561468780427304034207261184206613724550034961407, j := 0, a0 := 204 },
  { l := 325, y := 34, m := 94, w := 9903520332729786272902536095, j := 0, a0 := 205 },
  { l := 326, y := 22, m := 90, w := 152546678126011541142077807, j := 0, a0 := 205 },
  { l := 327, y := 11, m := 202, w := 775710017251477557859191514310820485203903826057503333662199, j := 0, a0 := 206 },
  { l := 328, y := 25, m := 204, w := 9399007391443415747763511128557590094608552997350967368150512, j := 0, a0 := 206 }
]

theorem smallPart07_c0 : ((smallPart07.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c1 : ((smallPart07.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c2 : ((smallPart07.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c3 : ((smallPart07.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c4 : ((smallPart07.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c5 : ((smallPart07.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c6 : ((smallPart07.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c7 : ((smallPart07.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c8 : ((smallPart07.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c9 : ((smallPart07.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c10 : ((smallPart07.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c11 : ((smallPart07.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c12 : ((smallPart07.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c13 : ((smallPart07.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c14 : ((smallPart07.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c15 : ((smallPart07.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c16 : ((smallPart07.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c17 : ((smallPart07.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c18 : ((smallPart07.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_c19 : ((smallPart07.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart07_ok : smallPart07.all smallOK = true := by
  have h20 : (smallPart07.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart07 smallOK 19 1 smallPart07_c19 h20
  have h18 := list_all_chunk smallPart07 smallOK 18 1 smallPart07_c18 h19
  have h17 := list_all_chunk smallPart07 smallOK 17 1 smallPart07_c17 h18
  have h16 := list_all_chunk smallPart07 smallOK 16 1 smallPart07_c16 h17
  have h15 := list_all_chunk smallPart07 smallOK 15 1 smallPart07_c15 h16
  have h14 := list_all_chunk smallPart07 smallOK 14 1 smallPart07_c14 h15
  have h13 := list_all_chunk smallPart07 smallOK 13 1 smallPart07_c13 h14
  have h12 := list_all_chunk smallPart07 smallOK 12 1 smallPart07_c12 h13
  have h11 := list_all_chunk smallPart07 smallOK 11 1 smallPart07_c11 h12
  have h10 := list_all_chunk smallPart07 smallOK 10 1 smallPart07_c10 h11
  have h9 := list_all_chunk smallPart07 smallOK 9 1 smallPart07_c9 h10
  have h8 := list_all_chunk smallPart07 smallOK 8 1 smallPart07_c8 h9
  have h7 := list_all_chunk smallPart07 smallOK 7 1 smallPart07_c7 h8
  have h6 := list_all_chunk smallPart07 smallOK 6 1 smallPart07_c6 h7
  have h5 := list_all_chunk smallPart07 smallOK 5 1 smallPart07_c5 h6
  have h4 := list_all_chunk smallPart07 smallOK 4 1 smallPart07_c4 h5
  have h3 := list_all_chunk smallPart07 smallOK 3 1 smallPart07_c3 h4
  have h2 := list_all_chunk smallPart07 smallOK 2 1 smallPart07_c2 h3
  have h1 := list_all_chunk smallPart07 smallOK 1 1 smallPart07_c1 h2
  have h0 := list_all_chunk smallPart07 smallOK 0 1 smallPart07_c0 h1
  simpa using h0

end Q281L
