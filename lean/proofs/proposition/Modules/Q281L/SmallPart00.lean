import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles for lengths 169 to 188, part 0 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart00 : List SmallW := [
  { l := 169, y := 27, m := 133, w := 5110092414670581608768056847564004766695, j := 0, a0 := 106 },
  { l := 170, y := 11, m := 115, w := 16344379948936701559925251963076087, j := 0, a0 := 107 },
  { l := 171, y := 7, m := 155, w := 5580669348911083449510911149072060791832689532, j := 0, a0 := 107 },
  { l := 172, y := 52, m := 113, w := 178738734634541528852469973372851, j := 0, a0 := 108 },
  { l := 173, y := 24, m := 112, w := 850886944542471010273512652691421, j := 0, a0 := 109 },
  { l := 174, y := 7, m := 68, w := 137781432234031430524, j := 0, a0 := 109 },
  { l := 175, y := 5, m := 122, w := 2092080633463897799670432251273739195, j := 0, a0 := 110 },
  { l := 176, y := 63, m := 30, w := 414952958, j := 0, a0 := 111 },
  { l := 177, y := 65, m := 125, w := 7762887705582975108215664427878807425, j := 0, a0 := 111 },
  { l := 178, y := 14, m := 117, w := 65377519795746806239701007852304349, j := 0, a0 := 112 },
  { l := 179, y := 55, m := 125, w := 19178387955604830525615937367491647471, j := 0, a0 := 112 },
  { l := 180, y := 25, m := 35, w := 10334694896, j := 0, a0 := 113 },
  { l := 181, y := 15, m := 22, w := 1785467, j := 0, a0 := 114 },
  { l := 182, y := 4, m := 75, w := 2282500004962161909182, j := 0, a0 := 114 },
  { l := 183, y := 61, m := 129, w := 11713821712854646687828525633043955693, j := 0, a0 := 115 },
  { l := 184, y := 36, m := 42, w := 11758706431, j := 0, a0 := 116 },
  { l := 185, y := 36, m := 123, w := 976475637012331447234696276122509055, j := 0, a0 := 116 },
  { l := 186, y := 19, m := 160, w := 316834839374910971184064060542590501082430717406, j := 0, a0 := 117 },
  { l := 187, y := 167, m := 179, w := 94421820356084493547211649337020296627211213821407037, j := 0, a0 := 117 },
  { l := 188, y := 75, m := 51, w := 628335443898413, j := 0, a0 := 118 }
]

theorem smallPart00_c0 : ((smallPart00.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c1 : ((smallPart00.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c2 : ((smallPart00.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c3 : ((smallPart00.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c4 : ((smallPart00.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c5 : ((smallPart00.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c6 : ((smallPart00.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c7 : ((smallPart00.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c8 : ((smallPart00.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c9 : ((smallPart00.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c10 : ((smallPart00.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c11 : ((smallPart00.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c12 : ((smallPart00.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c13 : ((smallPart00.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c14 : ((smallPart00.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c15 : ((smallPart00.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c16 : ((smallPart00.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c17 : ((smallPart00.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c18 : ((smallPart00.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_c19 : ((smallPart00.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart00_ok : smallPart00.all smallOK = true := by
  have h20 : (smallPart00.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart00 smallOK 19 1 smallPart00_c19 h20
  have h18 := list_all_chunk smallPart00 smallOK 18 1 smallPart00_c18 h19
  have h17 := list_all_chunk smallPart00 smallOK 17 1 smallPart00_c17 h18
  have h16 := list_all_chunk smallPart00 smallOK 16 1 smallPart00_c16 h17
  have h15 := list_all_chunk smallPart00 smallOK 15 1 smallPart00_c15 h16
  have h14 := list_all_chunk smallPart00 smallOK 14 1 smallPart00_c14 h15
  have h13 := list_all_chunk smallPart00 smallOK 13 1 smallPart00_c13 h14
  have h12 := list_all_chunk smallPart00 smallOK 12 1 smallPart00_c12 h13
  have h11 := list_all_chunk smallPart00 smallOK 11 1 smallPart00_c11 h12
  have h10 := list_all_chunk smallPart00 smallOK 10 1 smallPart00_c10 h11
  have h9 := list_all_chunk smallPart00 smallOK 9 1 smallPart00_c9 h10
  have h8 := list_all_chunk smallPart00 smallOK 8 1 smallPart00_c8 h9
  have h7 := list_all_chunk smallPart00 smallOK 7 1 smallPart00_c7 h8
  have h6 := list_all_chunk smallPart00 smallOK 6 1 smallPart00_c6 h7
  have h5 := list_all_chunk smallPart00 smallOK 5 1 smallPart00_c5 h6
  have h4 := list_all_chunk smallPart00 smallOK 4 1 smallPart00_c4 h5
  have h3 := list_all_chunk smallPart00 smallOK 3 1 smallPart00_c3 h4
  have h2 := list_all_chunk smallPart00 smallOK 2 1 smallPart00_c2 h3
  have h1 := list_all_chunk smallPart00 smallOK 1 1 smallPart00_c1 h2
  have h0 := list_all_chunk smallPart00 smallOK 0 1 smallPart00_c0 h1
  simpa using h0

end Q281L
