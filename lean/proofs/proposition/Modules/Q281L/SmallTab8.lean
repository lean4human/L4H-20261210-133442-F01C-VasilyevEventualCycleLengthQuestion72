import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles, part 8 of the table for lengths 169 to 725 (round5/gen_small.py from the T4516
witnesses), checked by `decide +kernel` one cycle at a time to keep the kernel's memory small. -/

namespace Q281L

def smallTab8 : List SmallW := [
  { l := 649, y := 11, m := 6, w := 5, j := 0, a0 := 409 },
  { l := 650, y := 23, m := 17, w := 16251, j := 0, a0 := 410 },
  { l := 651, y := 25, m := 56, w := 32630043165126384, j := 0, a0 := 410 },
  { l := 652, y := 5, m := 16, w := 26555, j := 0, a0 := 411 },
  { l := 653, y := 95, m := 336, w := 1775704639074419471783172456470137155428318411399364900616187918160468601074327840155540805962512255, j := 0, a0 := 411 },
  { l := 654, y := 25, m := 22, w := 1699568, j := 0, a0 := 412 },
  { l := 655, y := 14, m := 22, w := 2046781, j := 0, a0 := 413 },
  { l := 656, y := 54, m := 283, w := 6585704620357399814900537600395834332148602473671987106081915803318327327453873164159, j := 0, a0 := 413 },
  { l := 657, y := 43, m := 25, w := 15593228, j := 0, a0 := 414 },
  { l := 658, y := 17, m := 23, w := 1040115, j := 0, a0 := 415 },
  { l := 659, y := 7, m := 68, w := 137781432234031430524, j := 0, a0 := 415 },
  { l := 660, y := 5, m := 54, w := 8771696188155835, j := 0, a0 := 416 },
  { l := 661, y := 63, m := 30, w := 414952958, j := 0, a0 := 417 },
  { l := 662, y := 19, m := 29, w := 255556111, j := 0, a0 := 417 },
  { l := 663, y := 76, m := 27, w := 29031856, j := 0, a0 := 418 },
  { l := 664, y := 54, m := 374, w := 6553523140781490910217973404873264626724097911703456171812130353933178885015526997612888646257586846937568497535, j := 0, a0 := 418 },
  { l := 665, y := 25, m := 35, w := 10334694896, j := 0, a0 := 419 },
  { l := 666, y := 15, m := 22, w := 1785467, j := 0, a0 := 420 },
  { l := 667, y := 4, m := 75, w := 2282500004962161909182, j := 0, a0 := 420 },
  { l := 668, y := 62, m := 37, w := 59986543099, j := 0, a0 := 421 },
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
  { l := 688, y := 58, m := 58, w := 67212552110243199, j := 0, a0 := 434 },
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

theorem smallTab8_c0 : ((smallTab8.drop 0).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c1 : ((smallTab8.drop 1).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c2 : ((smallTab8.drop 2).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c3 : ((smallTab8.drop 3).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c4 : ((smallTab8.drop 4).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c5 : ((smallTab8.drop 5).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c6 : ((smallTab8.drop 6).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c7 : ((smallTab8.drop 7).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c8 : ((smallTab8.drop 8).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c9 : ((smallTab8.drop 9).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c10 : ((smallTab8.drop 10).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c11 : ((smallTab8.drop 11).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c12 : ((smallTab8.drop 12).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c13 : ((smallTab8.drop 13).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c14 : ((smallTab8.drop 14).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c15 : ((smallTab8.drop 15).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c16 : ((smallTab8.drop 16).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c17 : ((smallTab8.drop 17).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c18 : ((smallTab8.drop 18).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c19 : ((smallTab8.drop 19).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c20 : ((smallTab8.drop 20).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c21 : ((smallTab8.drop 21).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c22 : ((smallTab8.drop 22).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c23 : ((smallTab8.drop 23).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c24 : ((smallTab8.drop 24).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c25 : ((smallTab8.drop 25).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c26 : ((smallTab8.drop 26).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c27 : ((smallTab8.drop 27).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c28 : ((smallTab8.drop 28).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c29 : ((smallTab8.drop 29).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c30 : ((smallTab8.drop 30).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c31 : ((smallTab8.drop 31).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c32 : ((smallTab8.drop 32).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c33 : ((smallTab8.drop 33).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c34 : ((smallTab8.drop 34).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c35 : ((smallTab8.drop 35).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c36 : ((smallTab8.drop 36).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c37 : ((smallTab8.drop 37).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c38 : ((smallTab8.drop 38).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c39 : ((smallTab8.drop 39).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c40 : ((smallTab8.drop 40).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c41 : ((smallTab8.drop 41).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c42 : ((smallTab8.drop 42).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c43 : ((smallTab8.drop 43).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c44 : ((smallTab8.drop 44).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c45 : ((smallTab8.drop 45).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c46 : ((smallTab8.drop 46).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c47 : ((smallTab8.drop 47).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c48 : ((smallTab8.drop 48).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c49 : ((smallTab8.drop 49).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c50 : ((smallTab8.drop 50).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c51 : ((smallTab8.drop 51).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c52 : ((smallTab8.drop 52).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c53 : ((smallTab8.drop 53).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c54 : ((smallTab8.drop 54).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c55 : ((smallTab8.drop 55).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c56 : ((smallTab8.drop 56).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c57 : ((smallTab8.drop 57).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c58 : ((smallTab8.drop 58).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_c59 : ((smallTab8.drop 59).take 1).all smallOK = true := by decide +kernel

theorem smallTab8_ok : smallTab8.all smallOK = true := by
  have h60 : (smallTab8.drop 60).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h59 := list_all_chunk smallTab8 smallOK 59 1 smallTab8_c59 h60
  have h58 := list_all_chunk smallTab8 smallOK 58 1 smallTab8_c58 h59
  have h57 := list_all_chunk smallTab8 smallOK 57 1 smallTab8_c57 h58
  have h56 := list_all_chunk smallTab8 smallOK 56 1 smallTab8_c56 h57
  have h55 := list_all_chunk smallTab8 smallOK 55 1 smallTab8_c55 h56
  have h54 := list_all_chunk smallTab8 smallOK 54 1 smallTab8_c54 h55
  have h53 := list_all_chunk smallTab8 smallOK 53 1 smallTab8_c53 h54
  have h52 := list_all_chunk smallTab8 smallOK 52 1 smallTab8_c52 h53
  have h51 := list_all_chunk smallTab8 smallOK 51 1 smallTab8_c51 h52
  have h50 := list_all_chunk smallTab8 smallOK 50 1 smallTab8_c50 h51
  have h49 := list_all_chunk smallTab8 smallOK 49 1 smallTab8_c49 h50
  have h48 := list_all_chunk smallTab8 smallOK 48 1 smallTab8_c48 h49
  have h47 := list_all_chunk smallTab8 smallOK 47 1 smallTab8_c47 h48
  have h46 := list_all_chunk smallTab8 smallOK 46 1 smallTab8_c46 h47
  have h45 := list_all_chunk smallTab8 smallOK 45 1 smallTab8_c45 h46
  have h44 := list_all_chunk smallTab8 smallOK 44 1 smallTab8_c44 h45
  have h43 := list_all_chunk smallTab8 smallOK 43 1 smallTab8_c43 h44
  have h42 := list_all_chunk smallTab8 smallOK 42 1 smallTab8_c42 h43
  have h41 := list_all_chunk smallTab8 smallOK 41 1 smallTab8_c41 h42
  have h40 := list_all_chunk smallTab8 smallOK 40 1 smallTab8_c40 h41
  have h39 := list_all_chunk smallTab8 smallOK 39 1 smallTab8_c39 h40
  have h38 := list_all_chunk smallTab8 smallOK 38 1 smallTab8_c38 h39
  have h37 := list_all_chunk smallTab8 smallOK 37 1 smallTab8_c37 h38
  have h36 := list_all_chunk smallTab8 smallOK 36 1 smallTab8_c36 h37
  have h35 := list_all_chunk smallTab8 smallOK 35 1 smallTab8_c35 h36
  have h34 := list_all_chunk smallTab8 smallOK 34 1 smallTab8_c34 h35
  have h33 := list_all_chunk smallTab8 smallOK 33 1 smallTab8_c33 h34
  have h32 := list_all_chunk smallTab8 smallOK 32 1 smallTab8_c32 h33
  have h31 := list_all_chunk smallTab8 smallOK 31 1 smallTab8_c31 h32
  have h30 := list_all_chunk smallTab8 smallOK 30 1 smallTab8_c30 h31
  have h29 := list_all_chunk smallTab8 smallOK 29 1 smallTab8_c29 h30
  have h28 := list_all_chunk smallTab8 smallOK 28 1 smallTab8_c28 h29
  have h27 := list_all_chunk smallTab8 smallOK 27 1 smallTab8_c27 h28
  have h26 := list_all_chunk smallTab8 smallOK 26 1 smallTab8_c26 h27
  have h25 := list_all_chunk smallTab8 smallOK 25 1 smallTab8_c25 h26
  have h24 := list_all_chunk smallTab8 smallOK 24 1 smallTab8_c24 h25
  have h23 := list_all_chunk smallTab8 smallOK 23 1 smallTab8_c23 h24
  have h22 := list_all_chunk smallTab8 smallOK 22 1 smallTab8_c22 h23
  have h21 := list_all_chunk smallTab8 smallOK 21 1 smallTab8_c21 h22
  have h20 := list_all_chunk smallTab8 smallOK 20 1 smallTab8_c20 h21
  have h19 := list_all_chunk smallTab8 smallOK 19 1 smallTab8_c19 h20
  have h18 := list_all_chunk smallTab8 smallOK 18 1 smallTab8_c18 h19
  have h17 := list_all_chunk smallTab8 smallOK 17 1 smallTab8_c17 h18
  have h16 := list_all_chunk smallTab8 smallOK 16 1 smallTab8_c16 h17
  have h15 := list_all_chunk smallTab8 smallOK 15 1 smallTab8_c15 h16
  have h14 := list_all_chunk smallTab8 smallOK 14 1 smallTab8_c14 h15
  have h13 := list_all_chunk smallTab8 smallOK 13 1 smallTab8_c13 h14
  have h12 := list_all_chunk smallTab8 smallOK 12 1 smallTab8_c12 h13
  have h11 := list_all_chunk smallTab8 smallOK 11 1 smallTab8_c11 h12
  have h10 := list_all_chunk smallTab8 smallOK 10 1 smallTab8_c10 h11
  have h9 := list_all_chunk smallTab8 smallOK 9 1 smallTab8_c9 h10
  have h8 := list_all_chunk smallTab8 smallOK 8 1 smallTab8_c8 h9
  have h7 := list_all_chunk smallTab8 smallOK 7 1 smallTab8_c7 h8
  have h6 := list_all_chunk smallTab8 smallOK 6 1 smallTab8_c6 h7
  have h5 := list_all_chunk smallTab8 smallOK 5 1 smallTab8_c5 h6
  have h4 := list_all_chunk smallTab8 smallOK 4 1 smallTab8_c4 h5
  have h3 := list_all_chunk smallTab8 smallOK 3 1 smallTab8_c3 h4
  have h2 := list_all_chunk smallTab8 smallOK 2 1 smallTab8_c2 h3
  have h1 := list_all_chunk smallTab8 smallOK 1 1 smallTab8_c1 h2
  have h0 := list_all_chunk smallTab8 smallOK 0 1 smallTab8_c0 h1
  simpa using h0

end Q281L
