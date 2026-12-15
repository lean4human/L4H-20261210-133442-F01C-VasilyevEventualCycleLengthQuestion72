import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles, part 7 of the table for lengths 169 to 725 (round5/gen_small.py from the T4516
witnesses), checked by `decide +kernel` one cycle at a time to keep the kernel's memory small. -/

namespace Q281L

def smallTab7 : List SmallW := [
  { l := 589, y := 20, m := 403, w := 9777798490593033089790875987813378529807821861410223800330162074166251914250184647273869180959379097264703748776199533567, j := 0, a0 := 371 },
  { l := 590, y := 52, m := 189, w := 343162208256534807196142141608140978005420304935036124059, j := 0, a0 := 372 },
  { l := 591, y := 48, m := 273, w := 192522282737707413670464257296101963739861328964963181426872208959875389737331583, j := 0, a0 := 372 },
  { l := 592, y := 11, m := 185, w := 19423051386013386645169567577625137952378635632313057271, j := 0, a0 := 373 },
  { l := 593, y := 104, m := 339, w := 419680568161134068575963973332391629088196401704072935232959837942194394390848562572311116259423663071, j := 1, a0 := 374 },
  { l := 594, y := 25, m := 215, w := 6354616461324104153982496885234241414790380143063067309360738032, j := 0, a0 := 374 },
  { l := 595, y := 2, m := 0, w := 0, j := 0, a0 := 375 },
  { l := 596, y := 43, m := 0, w := 0, j := 0, a0 := 376 },
  { l := 597, y := 11, m := 376, w := 76886434847159577138343311829504232982131852804229660254335383062256799914020956997319698041577310026749181672951, j := 0, a0 := 376 },
  { l := 598, y := 4, m := 0, w := 0, j := 0, a0 := 377 },
  { l := 599, y := 25, m := 198, w := 159113636954221663397229097595905130105885783099908565167600, j := 0, a0 := 377 },
  { l := 600, y := 20, m := 280, w := 673355777870551597820152893062039152282059803926549266254210391381475227651800904703, j := 0, a0 := 378 },
  { l := 601, y := 18, m := 4, w := 6, j := 0, a0 := 379 },
  { l := 602, y := 16, m := 197, w := 45403471912114475625181400444781502617356666574320651107327, j := 0, a0 := 379 },
  { l := 603, y := 7, m := 7, w := 60, j := 0, a0 := 380 },
  { l := 604, y := 17, m := 0, w := 0, j := 0, a0 := 381 },
  { l := 605, y := 74, m := 285, w := 110743438805824402256085812413041376889922223386210795491101244710424132750605672407, j := 0, a0 := 381 },
  { l := 606, y := 5, m := 13, w := 1979, j := 0, a0 := 382 },
  { l := 607, y := 103, m := 221, w := 411780716957432282324621288359543913108367400269986859093017089967, j := 0, a0 := 382 },
  { l := 608, y := 4, m := 16, w := 40381, j := 0, a0 := 383 },
  { l := 609, y := 7, m := 0, w := 0, j := 0, a0 := 384 },
  { l := 610, y := 71, m := 207, w := 82944670529182186106037399689307837256087397023087099436203911, j := 0, a0 := 384 },
  { l := 611, y := 7, m := 19, w := 243644, j := 0, a0 := 385 },
  { l := 612, y := 11, m := 0, w := 0, j := 0, a0 := 386 },
  { l := 613, y := 75, m := 244, w := 13137480318611617589047145994312114654311100008394276941624328253492680954, j := 0, a0 := 386 },
  { l := 614, y := 2, m := 0, w := 0, j := 0, a0 := 387 },
  { l := 615, y := 67, m := 0, w := 0, j := 0, a0 := 388 },
  { l := 616, y := 4, m := 25, w := 8101342, j := 0, a0 := 388 },
  { l := 617, y := 5, m := 0, w := 0, j := 0, a0 := 389 },
  { l := 618, y := 36, m := 323, w := 7189843228880240515867600355901798483212882010399517264334264164254127424043089828234844318965503, j := 0, a0 := 389 },
  { l := 619, y := 25, m := 13, w := 3560, j := 0, a0 := 390 },
  { l := 620, y := 18, m := 4, w := 6, j := 0, a0 := 391 },
  { l := 621, y := 113, m := 225, w := 21033350907412465177710020916574705906321026975217501976425882155030, j := 0, a0 := 391 },
  { l := 622, y := 2, m := 0, w := 0, j := 0, a0 := 392 },
  { l := 623, y := 19, m := 0, w := 0, j := 0, a0 := 393 },
  { l := 624, y := 30, m := 127, w := 76918047796398534294442759588398685435, j := 0, a0 := 393 },
  { l := 625, y := 2, m := 0, w := 0, j := 0, a0 := 394 },
  { l := 626, y := 71, m := 332, w := 3681199733186683144124211382221720823404995589324552839339143252098113241110061992056240291310337927, j := 0, a0 := 394 },
  { l := 627, y := 25, m := 19, w := 323048, j := 0, a0 := 395 },
  { l := 628, y := 7, m := 0, w := 0, j := 0, a0 := 396 },
  { l := 629, y := 85, m := 231, w := 1346134458074397771373441338660781178004545726413920126491256457921980, j := 0, a0 := 396 },
  { l := 630, y := 19, m := 11, w := 527, j := 0, a0 := 397 },
  { l := 631, y := 11, m := 0, w := 0, j := 0, a0 := 398 },
  { l := 632, y := 56, m := 260, w := 573900181415640920879831013066141881599342666743798760767217495033974750015478, j := 0, a0 := 398 },
  { l := 633, y := 5, m := 16, w := 26555, j := 0, a0 := 399 },
  { l := 634, y := 96, m := 0, w := 0, j := 0, a0 := 400 },
  { l := 635, y := 25, m := 22, w := 1699568, j := 0, a0 := 400 },
  { l := 636, y := 5, m := 0, w := 0, j := 0, a0 := 401 },
  { l := 637, y := 36, m := 306, w := 51417112523832884015634616115526167926462093423294008983547201661868801601443639120678067967, j := 0, a0 := 401 },
  { l := 638, y := 50, m := 14, w := 7120, j := 0, a0 := 402 },
  { l := 639, y := 14, m := 2, w := 1, j := 0, a0 := 403 },
  { l := 640, y := 50, m := 281, w := 961126968144018636790774125216224855801111020734989930480622627960967830594511679989, j := 0, a0 := 403 },
  { l := 641, y := 2, m := 0, w := 0, j := 0, a0 := 404 },
  { l := 642, y := 76, m := 7, w := 60, j := 0, a0 := 405 },
  { l := 643, y := 19, m := 29, w := 255556111, j := 0, a0 := 405 },
  { l := 644, y := 3, m := 0, w := 0, j := 0, a0 := 406 },
  { l := 645, y := 71, m := 315, w := 26325561612202436616004923451149397978348591832726532599576167250876826419939143229787170799495, j := 0, a0 := 406 },
  { l := 646, y := 57, m := 23, w := 3914763, j := 0, a0 := 407 },
  { l := 647, y := 8, m := 6, w := 27, j := 0, a0 := 408 },
  { l := 648, y := 22, m := 264, w := 11690897855222120600873180618583812230659098855379399761556488024750433760674159, j := 0, a0 := 408 }
]

theorem smallTab7_c0 : ((smallTab7.drop 0).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c1 : ((smallTab7.drop 1).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c2 : ((smallTab7.drop 2).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c3 : ((smallTab7.drop 3).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c4 : ((smallTab7.drop 4).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c5 : ((smallTab7.drop 5).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c6 : ((smallTab7.drop 6).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c7 : ((smallTab7.drop 7).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c8 : ((smallTab7.drop 8).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c9 : ((smallTab7.drop 9).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c10 : ((smallTab7.drop 10).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c11 : ((smallTab7.drop 11).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c12 : ((smallTab7.drop 12).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c13 : ((smallTab7.drop 13).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c14 : ((smallTab7.drop 14).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c15 : ((smallTab7.drop 15).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c16 : ((smallTab7.drop 16).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c17 : ((smallTab7.drop 17).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c18 : ((smallTab7.drop 18).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c19 : ((smallTab7.drop 19).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c20 : ((smallTab7.drop 20).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c21 : ((smallTab7.drop 21).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c22 : ((smallTab7.drop 22).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c23 : ((smallTab7.drop 23).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c24 : ((smallTab7.drop 24).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c25 : ((smallTab7.drop 25).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c26 : ((smallTab7.drop 26).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c27 : ((smallTab7.drop 27).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c28 : ((smallTab7.drop 28).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c29 : ((smallTab7.drop 29).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c30 : ((smallTab7.drop 30).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c31 : ((smallTab7.drop 31).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c32 : ((smallTab7.drop 32).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c33 : ((smallTab7.drop 33).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c34 : ((smallTab7.drop 34).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c35 : ((smallTab7.drop 35).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c36 : ((smallTab7.drop 36).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c37 : ((smallTab7.drop 37).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c38 : ((smallTab7.drop 38).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c39 : ((smallTab7.drop 39).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c40 : ((smallTab7.drop 40).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c41 : ((smallTab7.drop 41).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c42 : ((smallTab7.drop 42).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c43 : ((smallTab7.drop 43).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c44 : ((smallTab7.drop 44).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c45 : ((smallTab7.drop 45).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c46 : ((smallTab7.drop 46).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c47 : ((smallTab7.drop 47).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c48 : ((smallTab7.drop 48).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c49 : ((smallTab7.drop 49).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c50 : ((smallTab7.drop 50).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c51 : ((smallTab7.drop 51).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c52 : ((smallTab7.drop 52).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c53 : ((smallTab7.drop 53).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c54 : ((smallTab7.drop 54).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c55 : ((smallTab7.drop 55).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c56 : ((smallTab7.drop 56).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c57 : ((smallTab7.drop 57).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c58 : ((smallTab7.drop 58).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_c59 : ((smallTab7.drop 59).take 1).all smallOK = true := by decide +kernel

theorem smallTab7_ok : smallTab7.all smallOK = true := by
  have h60 : (smallTab7.drop 60).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h59 := list_all_chunk smallTab7 smallOK 59 1 smallTab7_c59 h60
  have h58 := list_all_chunk smallTab7 smallOK 58 1 smallTab7_c58 h59
  have h57 := list_all_chunk smallTab7 smallOK 57 1 smallTab7_c57 h58
  have h56 := list_all_chunk smallTab7 smallOK 56 1 smallTab7_c56 h57
  have h55 := list_all_chunk smallTab7 smallOK 55 1 smallTab7_c55 h56
  have h54 := list_all_chunk smallTab7 smallOK 54 1 smallTab7_c54 h55
  have h53 := list_all_chunk smallTab7 smallOK 53 1 smallTab7_c53 h54
  have h52 := list_all_chunk smallTab7 smallOK 52 1 smallTab7_c52 h53
  have h51 := list_all_chunk smallTab7 smallOK 51 1 smallTab7_c51 h52
  have h50 := list_all_chunk smallTab7 smallOK 50 1 smallTab7_c50 h51
  have h49 := list_all_chunk smallTab7 smallOK 49 1 smallTab7_c49 h50
  have h48 := list_all_chunk smallTab7 smallOK 48 1 smallTab7_c48 h49
  have h47 := list_all_chunk smallTab7 smallOK 47 1 smallTab7_c47 h48
  have h46 := list_all_chunk smallTab7 smallOK 46 1 smallTab7_c46 h47
  have h45 := list_all_chunk smallTab7 smallOK 45 1 smallTab7_c45 h46
  have h44 := list_all_chunk smallTab7 smallOK 44 1 smallTab7_c44 h45
  have h43 := list_all_chunk smallTab7 smallOK 43 1 smallTab7_c43 h44
  have h42 := list_all_chunk smallTab7 smallOK 42 1 smallTab7_c42 h43
  have h41 := list_all_chunk smallTab7 smallOK 41 1 smallTab7_c41 h42
  have h40 := list_all_chunk smallTab7 smallOK 40 1 smallTab7_c40 h41
  have h39 := list_all_chunk smallTab7 smallOK 39 1 smallTab7_c39 h40
  have h38 := list_all_chunk smallTab7 smallOK 38 1 smallTab7_c38 h39
  have h37 := list_all_chunk smallTab7 smallOK 37 1 smallTab7_c37 h38
  have h36 := list_all_chunk smallTab7 smallOK 36 1 smallTab7_c36 h37
  have h35 := list_all_chunk smallTab7 smallOK 35 1 smallTab7_c35 h36
  have h34 := list_all_chunk smallTab7 smallOK 34 1 smallTab7_c34 h35
  have h33 := list_all_chunk smallTab7 smallOK 33 1 smallTab7_c33 h34
  have h32 := list_all_chunk smallTab7 smallOK 32 1 smallTab7_c32 h33
  have h31 := list_all_chunk smallTab7 smallOK 31 1 smallTab7_c31 h32
  have h30 := list_all_chunk smallTab7 smallOK 30 1 smallTab7_c30 h31
  have h29 := list_all_chunk smallTab7 smallOK 29 1 smallTab7_c29 h30
  have h28 := list_all_chunk smallTab7 smallOK 28 1 smallTab7_c28 h29
  have h27 := list_all_chunk smallTab7 smallOK 27 1 smallTab7_c27 h28
  have h26 := list_all_chunk smallTab7 smallOK 26 1 smallTab7_c26 h27
  have h25 := list_all_chunk smallTab7 smallOK 25 1 smallTab7_c25 h26
  have h24 := list_all_chunk smallTab7 smallOK 24 1 smallTab7_c24 h25
  have h23 := list_all_chunk smallTab7 smallOK 23 1 smallTab7_c23 h24
  have h22 := list_all_chunk smallTab7 smallOK 22 1 smallTab7_c22 h23
  have h21 := list_all_chunk smallTab7 smallOK 21 1 smallTab7_c21 h22
  have h20 := list_all_chunk smallTab7 smallOK 20 1 smallTab7_c20 h21
  have h19 := list_all_chunk smallTab7 smallOK 19 1 smallTab7_c19 h20
  have h18 := list_all_chunk smallTab7 smallOK 18 1 smallTab7_c18 h19
  have h17 := list_all_chunk smallTab7 smallOK 17 1 smallTab7_c17 h18
  have h16 := list_all_chunk smallTab7 smallOK 16 1 smallTab7_c16 h17
  have h15 := list_all_chunk smallTab7 smallOK 15 1 smallTab7_c15 h16
  have h14 := list_all_chunk smallTab7 smallOK 14 1 smallTab7_c14 h15
  have h13 := list_all_chunk smallTab7 smallOK 13 1 smallTab7_c13 h14
  have h12 := list_all_chunk smallTab7 smallOK 12 1 smallTab7_c12 h13
  have h11 := list_all_chunk smallTab7 smallOK 11 1 smallTab7_c11 h12
  have h10 := list_all_chunk smallTab7 smallOK 10 1 smallTab7_c10 h11
  have h9 := list_all_chunk smallTab7 smallOK 9 1 smallTab7_c9 h10
  have h8 := list_all_chunk smallTab7 smallOK 8 1 smallTab7_c8 h9
  have h7 := list_all_chunk smallTab7 smallOK 7 1 smallTab7_c7 h8
  have h6 := list_all_chunk smallTab7 smallOK 6 1 smallTab7_c6 h7
  have h5 := list_all_chunk smallTab7 smallOK 5 1 smallTab7_c5 h6
  have h4 := list_all_chunk smallTab7 smallOK 4 1 smallTab7_c4 h5
  have h3 := list_all_chunk smallTab7 smallOK 3 1 smallTab7_c3 h4
  have h2 := list_all_chunk smallTab7 smallOK 2 1 smallTab7_c2 h3
  have h1 := list_all_chunk smallTab7 smallOK 1 1 smallTab7_c1 h2
  have h0 := list_all_chunk smallTab7 smallOK 0 1 smallTab7_c0 h1
  simpa using h0

end Q281L
