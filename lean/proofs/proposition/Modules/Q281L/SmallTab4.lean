import Q281L.Small
import Q281L.ListChunk

/-! Explicit plain cycles, part 4 of the table for lengths 169 to 725 (round5/gen_small.py from the T4516
witnesses), checked by `decide +kernel` one cycle at a time to keep the kernel's memory small. -/

namespace Q281L

def smallTab4 : List SmallW := [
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
  { l := 428, y := 55, m := 297, w := 119104770833702407159879552723253692707138848259840814680633228790025070334294185007311870, j := 1, a0 := 270 },
  { l := 429, y := 58, m := 223, w := 6094075437304022461980420011686318937684988875548378868721425317887, j := 0, a0 := 270 },
  { l := 430, y := 5, m := 149, w := 633825300114114700748351601595, j := 0, a0 := 271 },
  { l := 431, y := 25, m := 198, w := 159113636954221663397229097595905130105885783099908565167600, j := 0, a0 := 271 },
  { l := 432, y := 28, m := 213, w := 4702652281562936305573466307761193490464029993601115021488617823, j := 0, a0 := 272 },
  { l := 433, y := 21, m := 146, w := 33451117797795944615823891692014741451964398, j := 0, a0 := 273 },
  { l := 434, y := 36, m := 203, w := 6188018975598522490520712142547539129099056923996190123466495, j := 0, a0 := 273 },
  { l := 435, y := 61, m := 148, w := 19807040628566084398385987251, j := 0, a0 := 274 },
  { l := 436, y := 45, m := 144, w := 10453474311811229752337372850976453818318847, j := 0, a0 := 275 },
  { l := 437, y := 32, m := 242, w := 1765923476355664448499051552621728660993564912357698082487553383240423167, j := 0, a0 := 275 },
  { l := 438, y := 41, m := 217, w := 96878590947369167412950220357441921425610726613417873829506185339, j := 0, a0 := 276 },
  { l := 439, y := 103, m := 248, w := 70465074845985675041724511989112176075622115095196529043413399545390421935, j := 0, a0 := 276 },
  { l := 440, y := 29, m := 228, w := 768436972427458136026308474588196301759983493266734057924186340127, j := 0, a0 := 277 },
  { l := 441, y := 12, m := 150, w := 535217884764735113853182267072235863231430382, j := 0, a0 := 278 },
  { l := 442, y := 54, m := 242, w := 1647788592925267630897420008515672717184346625129705841422082565244702591, j := 0, a0 := 278 },
  { l := 443, y := 61, m := 161, w := 1272748129970539723953533553885153372267700289203, j := 0, a0 := 279 },
  { l := 444, y := 101, m := 136, w := 40438186527646084930491605136105312053051, j := 0, a0 := 280 },
  { l := 445, y := 85, m := 141, w := 1096852771157520049593611584155806175462844, j := 0, a0 := 280 },
  { l := 446, y := 55, m := 210, w := 99510965637730870350033460814393171317967500178386467467226110, j := 0, a0 := 281 },
  { l := 447, y := 51, m := 131, w := 680564733841881762630027673380235247615, j := 0, a0 := 282 },
  { l := 448, y := 33, m := 233, w := 24589983117678660352841871186822281656319471784535489853573962884075, j := 0, a0 := 282 },
  { l := 449, y := 12, m := 158, w := 158424493890361547114382392665951310512660676334, j := 0, a0 := 283 },
  { l := 450, y := 107, m := 251, w := 843667759577737027019479044360024431198385472066409390808106273405287727043, j := 0, a0 := 283 },
  { l := 451, y := 27, m := 228, w := 202391301284557718963913667759313448840191045070391801682618486741615, j := 0, a0 := 284 },
  { l := 452, y := 21, m := 143, w := 9903520314283042199192993774, j := 0, a0 := 285 },
  { l := 453, y := 31, m := 188, w := 181287519583747722483591092002321352235576419191803934718, j := 0, a0 := 285 },
  { l := 454, y := 10, m := 247, w := 98871283530564714400880948204537131721124079647074235071308198547950542575, j := 0, a0 := 286 },
  { l := 455, y := 39, m := 142, w := 2090694862362246538488993230750921340747774, j := 0, a0 := 287 },
  { l := 456, y := 30, m := 236, w := 54268575843601784227752851694142796080519773110390688297705905175134139, j := 0, a0 := 287 },
  { l := 457, y := 5, m := 157, w := 85634861562357594131147758395199109679668001723, j := 0, a0 := 288 },
  { l := 458, y := 37, m := 153, w := 1406994765342540942835981388941709646988082138, j := 0, a0 := 288 },
  { l := 459, y := 41, m := 137, w := 84222014383306149361990624201796132791677, j := 0, a0 := 289 },
  { l := 460, y := 12, m := 147, w := 158456325028528675187087900398, j := 0, a0 := 290 },
  { l := 461, y := 23, m := 140, w := 127988614694480307451946110303929506957245, j := 0, a0 := 290 },
  { l := 462, y := 20, m := 232, w := 391577341294991000754125158178300856410577112197235185483682303259647, j := 0, a0 := 291 },
  { l := 463, y := 17, m := 144, w := 8362779449448986153955972923003685362991099, j := 0, a0 := 292 },
  { l := 464, y := 75, m := 150, w := 322611071454406865833998100219883316820504621, j := 0, a0 := 292 },
  { l := 465, y := 90, m := 159, w := 267135857013824299535926659489109343172928930623, j := 0, a0 := 293 },
  { l := 466, y := 55, m := 278, w := 226718566014254075073081380454420619545559263903667564922902035283334434153286265854, j := 1, a0 := 294 },
  { l := 467, y := 54, m := 147, w := 43115230728924289911836918888239823815966571, j := 0, a0 := 294 },
  { l := 468, y := 82, m := 270, w := 330406951470779812567774926455181897469491504338124561925987862721026022272957999, j := 0, a0 := 295 }
]

theorem smallTab4_c0 : ((smallTab4.drop 0).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c1 : ((smallTab4.drop 1).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c2 : ((smallTab4.drop 2).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c3 : ((smallTab4.drop 3).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c4 : ((smallTab4.drop 4).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c5 : ((smallTab4.drop 5).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c6 : ((smallTab4.drop 6).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c7 : ((smallTab4.drop 7).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c8 : ((smallTab4.drop 8).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c9 : ((smallTab4.drop 9).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c10 : ((smallTab4.drop 10).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c11 : ((smallTab4.drop 11).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c12 : ((smallTab4.drop 12).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c13 : ((smallTab4.drop 13).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c14 : ((smallTab4.drop 14).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c15 : ((smallTab4.drop 15).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c16 : ((smallTab4.drop 16).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c17 : ((smallTab4.drop 17).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c18 : ((smallTab4.drop 18).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c19 : ((smallTab4.drop 19).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c20 : ((smallTab4.drop 20).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c21 : ((smallTab4.drop 21).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c22 : ((smallTab4.drop 22).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c23 : ((smallTab4.drop 23).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c24 : ((smallTab4.drop 24).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c25 : ((smallTab4.drop 25).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c26 : ((smallTab4.drop 26).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c27 : ((smallTab4.drop 27).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c28 : ((smallTab4.drop 28).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c29 : ((smallTab4.drop 29).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c30 : ((smallTab4.drop 30).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c31 : ((smallTab4.drop 31).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c32 : ((smallTab4.drop 32).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c33 : ((smallTab4.drop 33).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c34 : ((smallTab4.drop 34).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c35 : ((smallTab4.drop 35).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c36 : ((smallTab4.drop 36).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c37 : ((smallTab4.drop 37).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c38 : ((smallTab4.drop 38).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c39 : ((smallTab4.drop 39).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c40 : ((smallTab4.drop 40).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c41 : ((smallTab4.drop 41).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c42 : ((smallTab4.drop 42).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c43 : ((smallTab4.drop 43).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c44 : ((smallTab4.drop 44).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c45 : ((smallTab4.drop 45).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c46 : ((smallTab4.drop 46).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c47 : ((smallTab4.drop 47).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c48 : ((smallTab4.drop 48).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c49 : ((smallTab4.drop 49).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c50 : ((smallTab4.drop 50).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c51 : ((smallTab4.drop 51).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c52 : ((smallTab4.drop 52).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c53 : ((smallTab4.drop 53).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c54 : ((smallTab4.drop 54).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c55 : ((smallTab4.drop 55).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c56 : ((smallTab4.drop 56).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c57 : ((smallTab4.drop 57).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c58 : ((smallTab4.drop 58).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_c59 : ((smallTab4.drop 59).take 1).all smallOK = true := by decide +kernel

theorem smallTab4_ok : smallTab4.all smallOK = true := by
  have h60 : (smallTab4.drop 60).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h59 := list_all_chunk smallTab4 smallOK 59 1 smallTab4_c59 h60
  have h58 := list_all_chunk smallTab4 smallOK 58 1 smallTab4_c58 h59
  have h57 := list_all_chunk smallTab4 smallOK 57 1 smallTab4_c57 h58
  have h56 := list_all_chunk smallTab4 smallOK 56 1 smallTab4_c56 h57
  have h55 := list_all_chunk smallTab4 smallOK 55 1 smallTab4_c55 h56
  have h54 := list_all_chunk smallTab4 smallOK 54 1 smallTab4_c54 h55
  have h53 := list_all_chunk smallTab4 smallOK 53 1 smallTab4_c53 h54
  have h52 := list_all_chunk smallTab4 smallOK 52 1 smallTab4_c52 h53
  have h51 := list_all_chunk smallTab4 smallOK 51 1 smallTab4_c51 h52
  have h50 := list_all_chunk smallTab4 smallOK 50 1 smallTab4_c50 h51
  have h49 := list_all_chunk smallTab4 smallOK 49 1 smallTab4_c49 h50
  have h48 := list_all_chunk smallTab4 smallOK 48 1 smallTab4_c48 h49
  have h47 := list_all_chunk smallTab4 smallOK 47 1 smallTab4_c47 h48
  have h46 := list_all_chunk smallTab4 smallOK 46 1 smallTab4_c46 h47
  have h45 := list_all_chunk smallTab4 smallOK 45 1 smallTab4_c45 h46
  have h44 := list_all_chunk smallTab4 smallOK 44 1 smallTab4_c44 h45
  have h43 := list_all_chunk smallTab4 smallOK 43 1 smallTab4_c43 h44
  have h42 := list_all_chunk smallTab4 smallOK 42 1 smallTab4_c42 h43
  have h41 := list_all_chunk smallTab4 smallOK 41 1 smallTab4_c41 h42
  have h40 := list_all_chunk smallTab4 smallOK 40 1 smallTab4_c40 h41
  have h39 := list_all_chunk smallTab4 smallOK 39 1 smallTab4_c39 h40
  have h38 := list_all_chunk smallTab4 smallOK 38 1 smallTab4_c38 h39
  have h37 := list_all_chunk smallTab4 smallOK 37 1 smallTab4_c37 h38
  have h36 := list_all_chunk smallTab4 smallOK 36 1 smallTab4_c36 h37
  have h35 := list_all_chunk smallTab4 smallOK 35 1 smallTab4_c35 h36
  have h34 := list_all_chunk smallTab4 smallOK 34 1 smallTab4_c34 h35
  have h33 := list_all_chunk smallTab4 smallOK 33 1 smallTab4_c33 h34
  have h32 := list_all_chunk smallTab4 smallOK 32 1 smallTab4_c32 h33
  have h31 := list_all_chunk smallTab4 smallOK 31 1 smallTab4_c31 h32
  have h30 := list_all_chunk smallTab4 smallOK 30 1 smallTab4_c30 h31
  have h29 := list_all_chunk smallTab4 smallOK 29 1 smallTab4_c29 h30
  have h28 := list_all_chunk smallTab4 smallOK 28 1 smallTab4_c28 h29
  have h27 := list_all_chunk smallTab4 smallOK 27 1 smallTab4_c27 h28
  have h26 := list_all_chunk smallTab4 smallOK 26 1 smallTab4_c26 h27
  have h25 := list_all_chunk smallTab4 smallOK 25 1 smallTab4_c25 h26
  have h24 := list_all_chunk smallTab4 smallOK 24 1 smallTab4_c24 h25
  have h23 := list_all_chunk smallTab4 smallOK 23 1 smallTab4_c23 h24
  have h22 := list_all_chunk smallTab4 smallOK 22 1 smallTab4_c22 h23
  have h21 := list_all_chunk smallTab4 smallOK 21 1 smallTab4_c21 h22
  have h20 := list_all_chunk smallTab4 smallOK 20 1 smallTab4_c20 h21
  have h19 := list_all_chunk smallTab4 smallOK 19 1 smallTab4_c19 h20
  have h18 := list_all_chunk smallTab4 smallOK 18 1 smallTab4_c18 h19
  have h17 := list_all_chunk smallTab4 smallOK 17 1 smallTab4_c17 h18
  have h16 := list_all_chunk smallTab4 smallOK 16 1 smallTab4_c16 h17
  have h15 := list_all_chunk smallTab4 smallOK 15 1 smallTab4_c15 h16
  have h14 := list_all_chunk smallTab4 smallOK 14 1 smallTab4_c14 h15
  have h13 := list_all_chunk smallTab4 smallOK 13 1 smallTab4_c13 h14
  have h12 := list_all_chunk smallTab4 smallOK 12 1 smallTab4_c12 h13
  have h11 := list_all_chunk smallTab4 smallOK 11 1 smallTab4_c11 h12
  have h10 := list_all_chunk smallTab4 smallOK 10 1 smallTab4_c10 h11
  have h9 := list_all_chunk smallTab4 smallOK 9 1 smallTab4_c9 h10
  have h8 := list_all_chunk smallTab4 smallOK 8 1 smallTab4_c8 h9
  have h7 := list_all_chunk smallTab4 smallOK 7 1 smallTab4_c7 h8
  have h6 := list_all_chunk smallTab4 smallOK 6 1 smallTab4_c6 h7
  have h5 := list_all_chunk smallTab4 smallOK 5 1 smallTab4_c5 h6
  have h4 := list_all_chunk smallTab4 smallOK 4 1 smallTab4_c4 h5
  have h3 := list_all_chunk smallTab4 smallOK 3 1 smallTab4_c3 h4
  have h2 := list_all_chunk smallTab4 smallOK 2 1 smallTab4_c2 h3
  have h1 := list_all_chunk smallTab4 smallOK 1 1 smallTab4_c1 h2
  have h0 := list_all_chunk smallTab4 smallOK 0 1 smallTab4_c0 h1
  simpa using h0

end Q281L
