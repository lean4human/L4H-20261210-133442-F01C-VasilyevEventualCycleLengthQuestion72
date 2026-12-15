import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart02

/-! Explicit plain cycles for lengths 229 to 248, part 3 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart03 : List SmallW := [
  { l := 229, y := 5, m := 113, w := 19807040627385905792948332475, j := 0, a0 := 144 },
  { l := 230, y := 51, m := 81, w := 4611686018152606159, j := 0, a0 := 145 },
  { l := 231, y := 62, m := 106, w := 9423042257539619855229420305469, j := 0, a0 := 145 },
  { l := 232, y := 5, m := 103, w := 788871237124616333149249403835, j := 0, a0 := 146 },
  { l := 233, y := 37, m := 199, w := 118763228121749834250621497792231786037956516023862021356506, j := 1, a0 := 147 },
  { l := 234, y := 25, m := 109, w := 50487759175975445321551961845488, j := 0, a0 := 147 },
  { l := 235, y := 14, m := 102, w := 2243040776559545713030144653277, j := 0, a0 := 148 },
  { l := 236, y := 25, m := 190, w := 616818135707974110375414659911553099301308127191693716976, j := 0, a0 := 148 },
  { l := 237, y := 13, m := 37, w := 132386647796, j := 0, a0 := 149 },
  { l := 238, y := 51, m := 88, w := 50774889035500443490265551, j := 0, a0 := 150 },
  { l := 239, y := 36, m := 181, w := 1206002375846021293432028120185840458784704688405061375, j := 0, a0 := 150 },
  { l := 240, y := 5, m := 131, w := 634804606627083853301882592944717757371, j := 0, a0 := 151 },
  { l := 241, y := 41, m := 16, w := 9207, j := 0, a0 := 152 },
  { l := 242, y := 36, m := 96, w := 22107588054723218152104107775, j := 0, a0 := 152 },
  { l := 243, y := 37, m := 128, w := 49161799658055374491835365160081980348, j := 0, a0 := 153 },
  { l := 244, y := 25, m := 212, w := 3274697113325711655649030482765799998419725036363986008700546544, j := 0, a0 := 153 },
  { l := 245, y := 77, m := 130, w := 332109691665759387280978277833117724723, j := 0, a0 := 154 },
  { l := 246, y := 17, m := 108, w := 59226133007682610383725467131643, j := 0, a0 := 155 },
  { l := 247, y := 25, m := 78, w := 18260000039697295273456, j := 0, a0 := 155 },
  { l := 248, y := 5, m := 120, w := 218076487865503387784186638775576507, j := 0, a0 := 156 }
]

theorem smallPart03_c0 : ((smallPart03.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c1 : ((smallPart03.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c2 : ((smallPart03.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c3 : ((smallPart03.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c4 : ((smallPart03.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c5 : ((smallPart03.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c6 : ((smallPart03.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c7 : ((smallPart03.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c8 : ((smallPart03.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c9 : ((smallPart03.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c10 : ((smallPart03.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c11 : ((smallPart03.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c12 : ((smallPart03.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c13 : ((smallPart03.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c14 : ((smallPart03.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c15 : ((smallPart03.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c16 : ((smallPart03.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c17 : ((smallPart03.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c18 : ((smallPart03.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_c19 : ((smallPart03.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart03_ok : smallPart03.all smallOK = true := by
  have h20 : (smallPart03.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart03 smallOK 19 1 smallPart03_c19 h20
  have h18 := list_all_chunk smallPart03 smallOK 18 1 smallPart03_c18 h19
  have h17 := list_all_chunk smallPart03 smallOK 17 1 smallPart03_c17 h18
  have h16 := list_all_chunk smallPart03 smallOK 16 1 smallPart03_c16 h17
  have h15 := list_all_chunk smallPart03 smallOK 15 1 smallPart03_c15 h16
  have h14 := list_all_chunk smallPart03 smallOK 14 1 smallPart03_c14 h15
  have h13 := list_all_chunk smallPart03 smallOK 13 1 smallPart03_c13 h14
  have h12 := list_all_chunk smallPart03 smallOK 12 1 smallPart03_c12 h13
  have h11 := list_all_chunk smallPart03 smallOK 11 1 smallPart03_c11 h12
  have h10 := list_all_chunk smallPart03 smallOK 10 1 smallPart03_c10 h11
  have h9 := list_all_chunk smallPart03 smallOK 9 1 smallPart03_c9 h10
  have h8 := list_all_chunk smallPart03 smallOK 8 1 smallPart03_c8 h9
  have h7 := list_all_chunk smallPart03 smallOK 7 1 smallPart03_c7 h8
  have h6 := list_all_chunk smallPart03 smallOK 6 1 smallPart03_c6 h7
  have h5 := list_all_chunk smallPart03 smallOK 5 1 smallPart03_c5 h6
  have h4 := list_all_chunk smallPart03 smallOK 4 1 smallPart03_c4 h5
  have h3 := list_all_chunk smallPart03 smallOK 3 1 smallPart03_c3 h4
  have h2 := list_all_chunk smallPart03 smallOK 2 1 smallPart03_c2 h3
  have h1 := list_all_chunk smallPart03 smallOK 1 1 smallPart03_c1 h2
  have h0 := list_all_chunk smallPart03 smallOK 0 1 smallPart03_c0 h1
  simpa using h0

end Q281L
