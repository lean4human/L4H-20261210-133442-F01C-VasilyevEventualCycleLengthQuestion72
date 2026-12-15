import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart15

/-! Explicit plain cycles for lengths 489 to 508, part 16 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart16 : List SmallW := [
  { l := 489, y := 54, m := 168, w := 173870168420825444630440969695304925179606047126939, j := 0, a0 := 308 },
  { l := 490, y := 15, m := 172, w := 2431938724518622457189005776273601851840095833815803, j := 0, a0 := 309 },
  { l := 491, y := 36, m := 178, w := 56630720196604649663267849823108571070650346767359743, j := 0, a0 := 309 },
  { l := 492, y := 30, m := 186, w := 35854367795728362074903530611257896784242832173732633087, j := 0, a0 := 310 },
  { l := 493, y := 55, m := 308, w := 145512547581707646814570190562942619937755695446166040703835157801458990340942451588847299582, j := 1, a0 := 311 },
  { l := 494, y := 68, m := 228, w := 195010413993728718783373440373962206005919644017548123799085610172398, j := 0, a0 := 311 },
  { l := 495, y := 131, m := 279, w := 11114635093549581548496706041529423537037102019210999969768034479958035262303280991, j := 0, a0 := 312 },
  { l := 496, y := 25, m := 204, w := 9399007391443415747763511128557590094608552997350967368150512, j := 0, a0 := 312 },
  { l := 497, y := 2, m := 154, w := 8563486156235761821650916273155773811702886127, j := 0, a0 := 313 },
  { l := 498, y := 12, m := 5, w := 13, j := 0, a0 := 314 },
  { l := 499, y := 71, m := 187, w := 28994928740661580627593139109431588388172977544888188807, j := 0, a0 := 314 },
  { l := 500, y := 58, m := 205, w := 731282352172548308986872126259684707307670216894180581441535, j := 0, a0 := 315 },
  { l := 501, y := 23, m := 20, w := 147323, j := 0, a0 := 316 },
  { l := 502, y := 56, m := 246, w := 28254775621690631175984824841947658575897038597723169319800854131846770678, j := 0, a0 := 316 },
  { l := 503, y := 82, m := 299, w := 11654539607853846021796482034202756814772216286896193504299486522856476783204925169237551, j := 0, a0 := 317 },
  { l := 504, y := 37, m := 196, w := 18329600355562942029248867020909123380318828912437469150170, j := 0, a0 := 317 },
  { l := 505, y := 26, m := 236, w := 51812173128846776054761898946384242903088907538020301230750332605853625, j := 0, a0 := 318 },
  { l := 506, y := 52, m := 195, w := 23097655999033252576100878800735931736376458791117161233307, j := 0, a0 := 319 },
  { l := 507, y := 32, m := 274, w := 385044565475414827340928514592203927479722657929926362853744417919750779474663167, j := 0, a0 := 319 },
  { l := 508, y := 11, m := 189, w := 362702052539972490917439301659294395082976199001439944695, j := 0, a0 := 320 }
]

theorem smallPart16_c0 : ((smallPart16.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c1 : ((smallPart16.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c2 : ((smallPart16.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c3 : ((smallPart16.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c4 : ((smallPart16.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c5 : ((smallPart16.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c6 : ((smallPart16.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c7 : ((smallPart16.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c8 : ((smallPart16.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c9 : ((smallPart16.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c10 : ((smallPart16.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c11 : ((smallPart16.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c12 : ((smallPart16.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c13 : ((smallPart16.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c14 : ((smallPart16.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c15 : ((smallPart16.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c16 : ((smallPart16.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c17 : ((smallPart16.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c18 : ((smallPart16.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_c19 : ((smallPart16.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart16_ok : smallPart16.all smallOK = true := by
  have h20 : (smallPart16.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart16 smallOK 19 1 smallPart16_c19 h20
  have h18 := list_all_chunk smallPart16 smallOK 18 1 smallPart16_c18 h19
  have h17 := list_all_chunk smallPart16 smallOK 17 1 smallPart16_c17 h18
  have h16 := list_all_chunk smallPart16 smallOK 16 1 smallPart16_c16 h17
  have h15 := list_all_chunk smallPart16 smallOK 15 1 smallPart16_c15 h16
  have h14 := list_all_chunk smallPart16 smallOK 14 1 smallPart16_c14 h15
  have h13 := list_all_chunk smallPart16 smallOK 13 1 smallPart16_c13 h14
  have h12 := list_all_chunk smallPart16 smallOK 12 1 smallPart16_c12 h13
  have h11 := list_all_chunk smallPart16 smallOK 11 1 smallPart16_c11 h12
  have h10 := list_all_chunk smallPart16 smallOK 10 1 smallPart16_c10 h11
  have h9 := list_all_chunk smallPart16 smallOK 9 1 smallPart16_c9 h10
  have h8 := list_all_chunk smallPart16 smallOK 8 1 smallPart16_c8 h9
  have h7 := list_all_chunk smallPart16 smallOK 7 1 smallPart16_c7 h8
  have h6 := list_all_chunk smallPart16 smallOK 6 1 smallPart16_c6 h7
  have h5 := list_all_chunk smallPart16 smallOK 5 1 smallPart16_c5 h6
  have h4 := list_all_chunk smallPart16 smallOK 4 1 smallPart16_c4 h5
  have h3 := list_all_chunk smallPart16 smallOK 3 1 smallPart16_c3 h4
  have h2 := list_all_chunk smallPart16 smallOK 2 1 smallPart16_c2 h3
  have h1 := list_all_chunk smallPart16 smallOK 1 1 smallPart16_c1 h2
  have h0 := list_all_chunk smallPart16 smallOK 0 1 smallPart16_c0 h1
  simpa using h0

end Q281L
