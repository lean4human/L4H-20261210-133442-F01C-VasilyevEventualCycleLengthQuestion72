import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart25

/-! Explicit plain cycles for lengths 689 to 708, part 26 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart26 : List SmallW := [
  { l := 689, y := 47, m := 76, w := 35271827502036823047951, j := 0, a0 := 434 },
  { l := 690, y := 11, m := 53, w := 944977594627935, j := 0, a0 := 435 },
  { l := 691, y := 122, m := 441, w := 1859356617850654393297883796125042572528998936864514486357915235224859891559418328078522608473090356525037838735509029013370775201497, j := 0, a0 := 435 },
  { l := 692, y := 25, m := 19, w := 323048, j := 0, a0 := 436 },
  { l := 693, y := 14, m := 21, w := 457629, j := 0, a0 := 437 },
  { l := 694, y := 37, m := 87, w := 72236702724171413602204634, j := 0, a0 := 437 },
  { l := 695, y := 38, m := 63, w := 967657056899006168, j := 0, a0 := 438 },
  { l := 696, y := 33, m := 63, w := 414239209780372459, j := 0, a0 := 439 },
  { l := 697, y := 35, m := 82, w := 2257396960130356675068894, j := 0, a0 := 439 },
  { l := 698, y := 11, m := 64, w := 3162471916008716127, j := 0, a0 := 440 },
  { l := 699, y := 79, m := 0, w := 0, j := 0, a0 := 441 },
  { l := 700, y := 36, m := 66, w := 34445144044957835007, j := 0, a0 := 441 },
  { l := 701, y := 19, m := 62, w := 12329897355394541, j := 0, a0 := 442 },
  { l := 702, y := 54, m := 322, w := 3594921614440120257933800177950899241606441005199758632167132082127063712021544914117422159482751, j := 0, a0 := 442 },
  { l := 703, y := 38, m := 74, w := 3238371241992925314776, j := 0, a0 := 443 },
  { l := 704, y := 17, m := 95, w := 3081528270018032551364255483, j := 0, a0 := 444 },
  { l := 705, y := 23, m := 111, w := 301537352241267835367341449775037, j := 0, a0 := 444 },
  { l := 706, y := 11, m := 79, w := 257334308832159340904439, j := 0, a0 := 445 },
  { l := 707, y := 42, m := 88, w := 129542618640401197723532031, j := 0, a0 := 446 },
  { l := 708, y := 71, m := 75, w := 17635913751018411523975, j := 0, a0 := 446 }
]

theorem smallPart26_c0 : ((smallPart26.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c1 : ((smallPart26.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c2 : ((smallPart26.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c3 : ((smallPart26.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c4 : ((smallPart26.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c5 : ((smallPart26.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c6 : ((smallPart26.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c7 : ((smallPart26.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c8 : ((smallPart26.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c9 : ((smallPart26.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c10 : ((smallPart26.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c11 : ((smallPart26.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c12 : ((smallPart26.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c13 : ((smallPart26.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c14 : ((smallPart26.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c15 : ((smallPart26.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c16 : ((smallPart26.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c17 : ((smallPart26.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c18 : ((smallPart26.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_c19 : ((smallPart26.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart26_ok : smallPart26.all smallOK = true := by
  have h20 : (smallPart26.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart26 smallOK 19 1 smallPart26_c19 h20
  have h18 := list_all_chunk smallPart26 smallOK 18 1 smallPart26_c18 h19
  have h17 := list_all_chunk smallPart26 smallOK 17 1 smallPart26_c17 h18
  have h16 := list_all_chunk smallPart26 smallOK 16 1 smallPart26_c16 h17
  have h15 := list_all_chunk smallPart26 smallOK 15 1 smallPart26_c15 h16
  have h14 := list_all_chunk smallPart26 smallOK 14 1 smallPart26_c14 h15
  have h13 := list_all_chunk smallPart26 smallOK 13 1 smallPart26_c13 h14
  have h12 := list_all_chunk smallPart26 smallOK 12 1 smallPart26_c12 h13
  have h11 := list_all_chunk smallPart26 smallOK 11 1 smallPart26_c11 h12
  have h10 := list_all_chunk smallPart26 smallOK 10 1 smallPart26_c10 h11
  have h9 := list_all_chunk smallPart26 smallOK 9 1 smallPart26_c9 h10
  have h8 := list_all_chunk smallPart26 smallOK 8 1 smallPart26_c8 h9
  have h7 := list_all_chunk smallPart26 smallOK 7 1 smallPart26_c7 h8
  have h6 := list_all_chunk smallPart26 smallOK 6 1 smallPart26_c6 h7
  have h5 := list_all_chunk smallPart26 smallOK 5 1 smallPart26_c5 h6
  have h4 := list_all_chunk smallPart26 smallOK 4 1 smallPart26_c4 h5
  have h3 := list_all_chunk smallPart26 smallOK 3 1 smallPart26_c3 h4
  have h2 := list_all_chunk smallPart26 smallOK 2 1 smallPart26_c2 h3
  have h1 := list_all_chunk smallPart26 smallOK 1 1 smallPart26_c1 h2
  have h0 := list_all_chunk smallPart26 smallOK 0 1 smallPart26_c0 h1
  simpa using h0

end Q281L
