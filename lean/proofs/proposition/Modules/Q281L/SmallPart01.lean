import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart00

/-! Explicit plain cycles for lengths 189 to 208, part 1 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart01 : List SmallW := [
  { l := 189, y := 53, m := 137, w := 80536033961736140022722297095846143451630, j := 0, a0 := 119 },
  { l := 190, y := 23, m := 149, w := 87937172833908808927248836808856852936755133, j := 0, a0 := 119 },
  { l := 191, y := 61, m := 161, w := 1272748129970539723953533553885153372267700289203, j := 0, a0 := 120 },
  { l := 192, y := 33, m := 74, w := 4492196421158056190955, j := 0, a0 := 121 },
  { l := 193, y := 25, m := 70, w := 551125728936125722096, j := 0, a0 := 121 },
  { l := 194, y := 8, m := 46, w := 31814807574509, j := 0, a0 := 122 },
  { l := 195, y := 66, m := 86, w := 144115188075855799, j := 0, a0 := 123 },
  { l := 196, y := 11, m := 44, w := 8387821551079, j := 0, a0 := 123 },
  { l := 197, y := 11, m := 144, w := 11060011322610859124156970638095839187942903, j := 0, a0 := 124 },
  { l := 198, y := 126, m := 145, w := 20290993652818294575421709914165640937462735, j := 0, a0 := 124 },
  { l := 199, y := 76, m := 50, w := 483070807240758, j := 0, a0 := 125 },
  { l := 200, y := 14, m := 144, w := 19807040628566084398385987549, j := 0, a0 := 126 },
  { l := 201, y := 29, m := 85, w := 18059175681042853400551158, j := 0, a0 := 126 },
  { l := 202, y := 5, m := 151, w := 1415681449294189967892092241676267416056691643, j := 0, a0 := 127 },
  { l := 203, y := 58, m := 58, w := 67212552110243199, j := 0, a0 := 128 },
  { l := 204, y := 25, m := 157, w := 90603612754828157945093903467281114627628265200, j := 0, a0 := 128 },
  { l := 205, y := 11, m := 53, w := 944977594627935, j := 0, a0 := 129 },
  { l := 206, y := 37, m := 153, w := 1406994765342540942835981388941709646988082138, j := 0, a0 := 129 },
  { l := 207, y := 14, m := 154, w := 245308197183836874363933529565216374951772125, j := 0, a0 := 130 },
  { l := 208, y := 14, m := 152, w := 2676089423823674816598367449849972177489625053, j := 0, a0 := 131 }
]

theorem smallPart01_c0 : ((smallPart01.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c1 : ((smallPart01.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c2 : ((smallPart01.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c3 : ((smallPart01.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c4 : ((smallPart01.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c5 : ((smallPart01.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c6 : ((smallPart01.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c7 : ((smallPart01.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c8 : ((smallPart01.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c9 : ((smallPart01.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c10 : ((smallPart01.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c11 : ((smallPart01.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c12 : ((smallPart01.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c13 : ((smallPart01.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c14 : ((smallPart01.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c15 : ((smallPart01.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c16 : ((smallPart01.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c17 : ((smallPart01.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c18 : ((smallPart01.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_c19 : ((smallPart01.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart01_ok : smallPart01.all smallOK = true := by
  have h20 : (smallPart01.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart01 smallOK 19 1 smallPart01_c19 h20
  have h18 := list_all_chunk smallPart01 smallOK 18 1 smallPart01_c18 h19
  have h17 := list_all_chunk smallPart01 smallOK 17 1 smallPart01_c17 h18
  have h16 := list_all_chunk smallPart01 smallOK 16 1 smallPart01_c16 h17
  have h15 := list_all_chunk smallPart01 smallOK 15 1 smallPart01_c15 h16
  have h14 := list_all_chunk smallPart01 smallOK 14 1 smallPart01_c14 h15
  have h13 := list_all_chunk smallPart01 smallOK 13 1 smallPart01_c13 h14
  have h12 := list_all_chunk smallPart01 smallOK 12 1 smallPart01_c12 h13
  have h11 := list_all_chunk smallPart01 smallOK 11 1 smallPart01_c11 h12
  have h10 := list_all_chunk smallPart01 smallOK 10 1 smallPart01_c10 h11
  have h9 := list_all_chunk smallPart01 smallOK 9 1 smallPart01_c9 h10
  have h8 := list_all_chunk smallPart01 smallOK 8 1 smallPart01_c8 h9
  have h7 := list_all_chunk smallPart01 smallOK 7 1 smallPart01_c7 h8
  have h6 := list_all_chunk smallPart01 smallOK 6 1 smallPart01_c6 h7
  have h5 := list_all_chunk smallPart01 smallOK 5 1 smallPart01_c5 h6
  have h4 := list_all_chunk smallPart01 smallOK 4 1 smallPart01_c4 h5
  have h3 := list_all_chunk smallPart01 smallOK 3 1 smallPart01_c3 h4
  have h2 := list_all_chunk smallPart01 smallOK 2 1 smallPart01_c2 h3
  have h1 := list_all_chunk smallPart01 smallOK 1 1 smallPart01_c1 h2
  have h0 := list_all_chunk smallPart01 smallOK 0 1 smallPart01_c0 h1
  simpa using h0

end Q281L
