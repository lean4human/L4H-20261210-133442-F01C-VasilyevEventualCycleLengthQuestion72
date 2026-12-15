import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart10

/-! Explicit plain cycles for lengths 389 to 408, part 11 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart11 : List SmallW := [
  { l := 389, y := 9, m := 221, w := 1428047051347863417966889410057120138872492810121550534559613710267, j := 0, a0 := 245 },
  { l := 390, y := 66, m := 156, w := 34253944624943037779224163380902584021537521499, j := 0, a0 := 246 },
  { l := 391, y := 11, m := 154, w := 10716640527611077381942481254965408221755854543, j := 0, a0 := 246 },
  { l := 392, y := 11, m := 228, w := 186791886718101817755956606231721146086441170651038218959459003907575, j := 0, a0 := 247 },
  { l := 393, y := 109, m := 213, w := 1901855006251033276985430974234256850204321354596158861832171486, j := 0, a0 := 247 },
  { l := 394, y := 11, m := 174, w := 5986310706507420888258158192113828170333247852215235, j := 0, a0 := 248 },
  { l := 395, y := 51, m := 169, w := 292066582749761840496878534630896573340171703836667, j := 0, a0 := 249 },
  { l := 396, y := 22, m := 269, w := 397046970837010418970517418727497169566341607822631196884871327603085329202381167, j := 0, a0 := 249 },
  { l := 397, y := 11, m := 174, w := 3459454103451268159888842954813766209925818392723447, j := 0, a0 := 250 },
  { l := 398, y := 78, m := 169, w := 280608314367533365487404346416353968304435376123350, j := 0, a0 := 251 },
  { l := 399, y := 61, m := 179, w := 178441952744195334806075942934836587666160355435863643, j := 0, a0 := 251 },
  { l := 400, y := 95, m := 178, w := 82871298981943355217323839394356512373730018448105259, j := 0, a0 := 252 },
  { l := 401, y := 218, m := 276, w := 60675848103809309571551086696900291991836271060137963877652807485537197450757782771, j := 1, a0 := 253 },
  { l := 402, y := 99, m := 39, w := 68165023648, j := 0, a0 := 253 },
  { l := 403, y := 26, m := 189, w := 121988232805620881367880136168420703815732166548767829885, j := 0, a0 := 254 },
  { l := 404, y := 25, m := 187, w := 28339848015472788765809401485834372791712304273190481392, j := 0, a0 := 254 },
  { l := 405, y := 11, m := 199, w := 399743299966517536089969541353247070119595341353025635827703, j := 0, a0 := 255 },
  { l := 406, y := 15, m := 172, w := 2431938724518622457189005776273601851840095833815803, j := 0, a0 := 256 },
  { l := 407, y := 54, m := 180, w := 603001187923010646716014060092920229392352344202530687, j := 0, a0 := 256 },
  { l := 408, y := 20, m := 187, w := 71708735591456724149807061222515793568485664347465266175, j := 0, a0 := 257 }
]

theorem smallPart11_c0 : ((smallPart11.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c1 : ((smallPart11.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c2 : ((smallPart11.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c3 : ((smallPart11.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c4 : ((smallPart11.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c5 : ((smallPart11.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c6 : ((smallPart11.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c7 : ((smallPart11.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c8 : ((smallPart11.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c9 : ((smallPart11.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c10 : ((smallPart11.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c11 : ((smallPart11.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c12 : ((smallPart11.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c13 : ((smallPart11.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c14 : ((smallPart11.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c15 : ((smallPart11.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c16 : ((smallPart11.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c17 : ((smallPart11.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c18 : ((smallPart11.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_c19 : ((smallPart11.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart11_ok : smallPart11.all smallOK = true := by
  have h20 : (smallPart11.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart11 smallOK 19 1 smallPart11_c19 h20
  have h18 := list_all_chunk smallPart11 smallOK 18 1 smallPart11_c18 h19
  have h17 := list_all_chunk smallPart11 smallOK 17 1 smallPart11_c17 h18
  have h16 := list_all_chunk smallPart11 smallOK 16 1 smallPart11_c16 h17
  have h15 := list_all_chunk smallPart11 smallOK 15 1 smallPart11_c15 h16
  have h14 := list_all_chunk smallPart11 smallOK 14 1 smallPart11_c14 h15
  have h13 := list_all_chunk smallPart11 smallOK 13 1 smallPart11_c13 h14
  have h12 := list_all_chunk smallPart11 smallOK 12 1 smallPart11_c12 h13
  have h11 := list_all_chunk smallPart11 smallOK 11 1 smallPart11_c11 h12
  have h10 := list_all_chunk smallPart11 smallOK 10 1 smallPart11_c10 h11
  have h9 := list_all_chunk smallPart11 smallOK 9 1 smallPart11_c9 h10
  have h8 := list_all_chunk smallPart11 smallOK 8 1 smallPart11_c8 h9
  have h7 := list_all_chunk smallPart11 smallOK 7 1 smallPart11_c7 h8
  have h6 := list_all_chunk smallPart11 smallOK 6 1 smallPart11_c6 h7
  have h5 := list_all_chunk smallPart11 smallOK 5 1 smallPart11_c5 h6
  have h4 := list_all_chunk smallPart11 smallOK 4 1 smallPart11_c4 h5
  have h3 := list_all_chunk smallPart11 smallOK 3 1 smallPart11_c3 h4
  have h2 := list_all_chunk smallPart11 smallOK 2 1 smallPart11_c2 h3
  have h1 := list_all_chunk smallPart11 smallOK 1 1 smallPart11_c1 h2
  have h0 := list_all_chunk smallPart11 smallOK 0 1 smallPart11_c0 h1
  simpa using h0

end Q281L
