import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart11

/-! Explicit plain cycles for lengths 409 to 428, part 12 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart12 : List SmallW := [
  { l := 409, y := 30, m := 137, w := 154742504910672534362390527, j := 0, a0 := 258 },
  { l := 410, y := 25, m := 232, w := 5846006549323611672814739330865132077443551391472, j := 0, a0 := 258 },
  { l := 411, y := 8, m := 157, w := 134161283114360229453304181242367243568329784797, j := 0, a0 := 259 },
  { l := 412, y := 25, m := 204, w := 9399007391443415747763511128557590094608552997350967368150512, j := 0, a0 := 259 },
  { l := 413, y := 25, m := 155, w := 40564819207303340847894502502128, j := 0, a0 := 260 },
  { l := 414, y := 11, m := 24, w := 2080231, j := 0, a0 := 261 },
  { l := 415, y := 22, m := 252, w := 3133847830517125306484319269376531719659778191305328823738138951702237643119, j := 0, a0 := 261 },
  { l := 416, y := 58, m := 205, w := 731282352172548308986872126259684707307670216894180581441535, j := 0, a0 := 262 },
  { l := 417, y := 17, m := 141, w := 2475880078570760549798248443, j := 0, a0 := 263 },
  { l := 418, y := 24, m := 103, w := 3779389688093236532213534685135, j := 0, a0 := 263 },
  { l := 419, y := 82, m := 299, w := 11654539607853846021796482034202756814772216286896193504299486522856476783204925169237551, j := 0, a0 := 264 },
  { l := 420, y := 37, m := 196, w := 18329600355562942029248867020909123380318828912437469150170, j := 0, a0 := 264 },
  { l := 421, y := 26, m := 236, w := 51812173128846776054761898946384242903088907538020301230750332605853625, j := 0, a0 := 265 },
  { l := 422, y := 82, m := 243, w := 5955694003800141517282313383239569390622029789464626620649936536297307695, j := 0, a0 := 266 },
  { l := 423, y := 55, m := 103, w := 612703929652020194837101713391, j := 0, a0 := 266 },
  { l := 424, y := 11, m := 189, w := 362702052539972490917439301659294395082976199001439944695, j := 0, a0 := 267 },
  { l := 425, y := 11, m := 142, w := 4951760157141521099596496887, j := 0, a0 := 268 },
  { l := 426, y := 25, m := 225, w := 6483060554077591086075941199430965829026838747276833409449485856496, j := 0, a0 := 268 },
  { l := 427, y := 60, m := 198, w := 86896855201290235640360562216776774318796327824240420992439, j := 0, a0 := 269 },
  { l := 428, y := 55, m := 297, w := 119104770833702407159879552723253692707138848259840814680633228790025070334294185007311870, j := 1, a0 := 270 }
]

theorem smallPart12_c0 : ((smallPart12.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c1 : ((smallPart12.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c2 : ((smallPart12.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c3 : ((smallPart12.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c4 : ((smallPart12.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c5 : ((smallPart12.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c6 : ((smallPart12.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c7 : ((smallPart12.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c8 : ((smallPart12.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c9 : ((smallPart12.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c10 : ((smallPart12.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c11 : ((smallPart12.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c12 : ((smallPart12.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c13 : ((smallPart12.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c14 : ((smallPart12.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c15 : ((smallPart12.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c16 : ((smallPart12.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c17 : ((smallPart12.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c18 : ((smallPart12.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_c19 : ((smallPart12.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart12_ok : smallPart12.all smallOK = true := by
  have h20 : (smallPart12.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart12 smallOK 19 1 smallPart12_c19 h20
  have h18 := list_all_chunk smallPart12 smallOK 18 1 smallPart12_c18 h19
  have h17 := list_all_chunk smallPart12 smallOK 17 1 smallPart12_c17 h18
  have h16 := list_all_chunk smallPart12 smallOK 16 1 smallPart12_c16 h17
  have h15 := list_all_chunk smallPart12 smallOK 15 1 smallPart12_c15 h16
  have h14 := list_all_chunk smallPart12 smallOK 14 1 smallPart12_c14 h15
  have h13 := list_all_chunk smallPart12 smallOK 13 1 smallPart12_c13 h14
  have h12 := list_all_chunk smallPart12 smallOK 12 1 smallPart12_c12 h13
  have h11 := list_all_chunk smallPart12 smallOK 11 1 smallPart12_c11 h12
  have h10 := list_all_chunk smallPart12 smallOK 10 1 smallPart12_c10 h11
  have h9 := list_all_chunk smallPart12 smallOK 9 1 smallPart12_c9 h10
  have h8 := list_all_chunk smallPart12 smallOK 8 1 smallPart12_c8 h9
  have h7 := list_all_chunk smallPart12 smallOK 7 1 smallPart12_c7 h8
  have h6 := list_all_chunk smallPart12 smallOK 6 1 smallPart12_c6 h7
  have h5 := list_all_chunk smallPart12 smallOK 5 1 smallPart12_c5 h6
  have h4 := list_all_chunk smallPart12 smallOK 4 1 smallPart12_c4 h5
  have h3 := list_all_chunk smallPart12 smallOK 3 1 smallPart12_c3 h4
  have h2 := list_all_chunk smallPart12 smallOK 2 1 smallPart12_c2 h3
  have h1 := list_all_chunk smallPart12 smallOK 1 1 smallPart12_c1 h2
  have h0 := list_all_chunk smallPart12 smallOK 0 1 smallPart12_c0 h1
  simpa using h0

end Q281L
