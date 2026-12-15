import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart04

/-! Explicit plain cycles for lengths 269 to 288, part 5 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart05 : List SmallW := [
  { l := 269, y := 54, m := 122, w := 488237818506165723617348138061254527, j := 0, a0 := 169 },
  { l := 270, y := 19, m := 144, w := 8152339386408212266111043075229166966947294, j := 0, a0 := 170 },
  { l := 271, y := 109, m := 221, w := 567955422724745911778294829773962830564265459132547631853753675742, j := 0, a0 := 170 },
  { l := 272, y := 50, m := 31, w := 1870257104, j := 0, a0 := 171 },
  { l := 273, y := 9, m := 120, w := 503652795278482742877265458521662959, j := 0, a0 := 172 },
  { l := 274, y := 73, m := 88, w := 144473405448342827204409268, j := 0, a0 := 172 },
  { l := 275, y := 13, m := 126, w := 2658455991879316755628959189265276664, j := 0, a0 := 173 },
  { l := 276, y := 15, m := 18, w := 32503, j := 0, a0 := 174 },
  { l := 277, y := 16, m := 125, w := 13041333262602552797355635689710940063, j := 0, a0 := 174 },
  { l := 278, y := 3, m := 125, w := 16116889448911447772072494672693214703, j := 0, a0 := 175 },
  { l := 279, y := 96, m := 144, w := 1237940039285380274899124223, j := 0, a0 := 176 },
  { l := 280, y := 44, m := 45, w := 16301511601923, j := 0, a0 := 176 },
  { l := 281, y := 11, m := 137, w := 83863295209068046682359300776723759218167, j := 0, a0 := 177 },
  { l := 282, y := 103, m := 153, w := 4633316652542255179912881554330721413523691439, j := 0, a0 := 177 },
  { l := 283, y := 34, m := 166, w := 45203410873756900593296396648182605471246039646207, j := 0, a0 := 178 },
  { l := 284, y := 21, m := 143, w := 9903520314283042199192993774, j := 0, a0 := 179 },
  { l := 285, y := 23, m := 113, w := 2897685781508681649632589614385085, j := 0, a0 := 179 },
  { l := 286, y := 5, m := 144, w := 10734501786760709975341990499420641179925435, j := 0, a0 := 180 },
  { l := 287, y := 45, m := 139, w := 154742504910672534362390527, j := 0, a0 := 181 },
  { l := 288, y := 25, m := 150, w := 687008114352685438421887391962921035515227888, j := 0, a0 := 181 }
]

theorem smallPart05_c0 : ((smallPart05.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c1 : ((smallPart05.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c2 : ((smallPart05.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c3 : ((smallPart05.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c4 : ((smallPart05.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c5 : ((smallPart05.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c6 : ((smallPart05.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c7 : ((smallPart05.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c8 : ((smallPart05.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c9 : ((smallPart05.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c10 : ((smallPart05.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c11 : ((smallPart05.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c12 : ((smallPart05.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c13 : ((smallPart05.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c14 : ((smallPart05.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c15 : ((smallPart05.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c16 : ((smallPart05.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c17 : ((smallPart05.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c18 : ((smallPart05.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_c19 : ((smallPart05.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart05_ok : smallPart05.all smallOK = true := by
  have h20 : (smallPart05.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart05 smallOK 19 1 smallPart05_c19 h20
  have h18 := list_all_chunk smallPart05 smallOK 18 1 smallPart05_c18 h19
  have h17 := list_all_chunk smallPart05 smallOK 17 1 smallPart05_c17 h18
  have h16 := list_all_chunk smallPart05 smallOK 16 1 smallPart05_c16 h17
  have h15 := list_all_chunk smallPart05 smallOK 15 1 smallPart05_c15 h16
  have h14 := list_all_chunk smallPart05 smallOK 14 1 smallPart05_c14 h15
  have h13 := list_all_chunk smallPart05 smallOK 13 1 smallPart05_c13 h14
  have h12 := list_all_chunk smallPart05 smallOK 12 1 smallPart05_c12 h13
  have h11 := list_all_chunk smallPart05 smallOK 11 1 smallPart05_c11 h12
  have h10 := list_all_chunk smallPart05 smallOK 10 1 smallPart05_c10 h11
  have h9 := list_all_chunk smallPart05 smallOK 9 1 smallPart05_c9 h10
  have h8 := list_all_chunk smallPart05 smallOK 8 1 smallPart05_c8 h9
  have h7 := list_all_chunk smallPart05 smallOK 7 1 smallPart05_c7 h8
  have h6 := list_all_chunk smallPart05 smallOK 6 1 smallPart05_c6 h7
  have h5 := list_all_chunk smallPart05 smallOK 5 1 smallPart05_c5 h6
  have h4 := list_all_chunk smallPart05 smallOK 4 1 smallPart05_c4 h5
  have h3 := list_all_chunk smallPart05 smallOK 3 1 smallPart05_c3 h4
  have h2 := list_all_chunk smallPart05 smallOK 2 1 smallPart05_c2 h3
  have h1 := list_all_chunk smallPart05 smallOK 1 1 smallPart05_c1 h2
  have h0 := list_all_chunk smallPart05 smallOK 0 1 smallPart05_c0 h1
  simpa using h0

end Q281L
