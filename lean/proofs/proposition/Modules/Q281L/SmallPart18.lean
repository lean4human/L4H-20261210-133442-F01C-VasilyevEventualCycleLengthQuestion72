import Q281L.Small
import Q281L.ListChunk
import Q281L.SmallPart17

/-! Explicit plain cycles for lengths 529 to 548, part 18 of the table for lengths 169 to 725
(round5/gen_small.py from the T4516 witnesses). Each cycle is checked by its own `decide +kernel`
theorem, and a file holds at most 20 of them, to keep the kernel's memory and the number of
elaboration threads small. -/

namespace Q281L

def smallPart18 : List SmallW := [
  { l := 529, y := 24, m := 122, w := 1203754648161612907062589603734091727, j := 0, a0 := 333 },
  { l := 530, y := 55, m := 210, w := 99510965637730870350033460814393171317967500178386467467226110, j := 0, a0 := 334 },
  { l := 531, y := 126, m := 223, w := 1992516331055871267186875002703795796424580667939794286494714551247, j := 1, a0 := 335 },
  { l := 532, y := 29, m := 45, w := 4943366700295, j := 0, a0 := 335 },
  { l := 533, y := 54, m := 216, w := 36502689861145939650768524866225473427008786768245316868640578407, j := 0, a0 := 336 },
  { l := 534, y := 107, m := 242, w := 2648556743226086137829434006395217664503137153614766742221721590000713667, j := 0, a0 := 336 },
  { l := 535, y := 15, m := 212, w := 1423718075617939220731667451359670670439159035072355057540124407, j := 0, a0 := 337 },
  { l := 536, y := 82, m := 404, w := 19325853982385736604216768433202624070220226647194346421277601678602405749649321378282309952267123938932007576015298395695, j := 1, a0 := 338 },
  { l := 537, y := 62, m := 154, w := 8543933447688288313487156624574599233444772925, j := 0, a0 := 338 },
  { l := 538, y := 9, m := 240, w := 274113315791972084145720509409796274540510333765938574680595378871332795, j := 0, a0 := 339 },
  { l := 539, y := 97, m := 328, w := 255775547764163246674079461122741174444197529503561404609658201112021664052946655924689001290133351, j := 1, a0 := 340 },
  { l := 540, y := 30, m := 230, w := 780041655974914875133493761495848824023678576070192495196342440689595, j := 0, a0 := 340 },
  { l := 541, y := 107, m := 225, w := 18689377208906721101193484731507442394628498825341602236743976144835, j := 0, a0 := 341 },
  { l := 542, y := 37, m := 153, w := 1406994765342540942835981388941709646988082138, j := 0, a0 := 341 },
  { l := 543, y := 82, m := 361, w := 12558222248725058412406837002075038409543476351686323575683474960978858971620563688823981822530247301299759, j := 0, a0 := 342 },
  { l := 544, y := 12, m := 147, w := 158456325028528675187087900398, j := 0, a0 := 343 },
  { l := 545, y := 16, m := 234, w := 13776713725745340753845882900817174198057082136549184126564302948563967, j := 0, a0 := 343 },
  { l := 546, y := 45, m := 155, w := 21224385793557793533989376183508901999463628799, j := 0, a0 := 344 },
  { l := 547, y := 55, m := 374, w := 2993194555339099314990979259559923345660851172319998484114472365388554027817707505493608831481653056751990139902, j := 1, a0 := 345 },
  { l := 548, y := 77, m := 142, w := 1186646770822053154503358185874429711480551, j := 0, a0 := 345 }
]

theorem smallPart18_c0 : ((smallPart18.drop 0).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c1 : ((smallPart18.drop 1).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c2 : ((smallPart18.drop 2).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c3 : ((smallPart18.drop 3).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c4 : ((smallPart18.drop 4).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c5 : ((smallPart18.drop 5).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c6 : ((smallPart18.drop 6).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c7 : ((smallPart18.drop 7).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c8 : ((smallPart18.drop 8).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c9 : ((smallPart18.drop 9).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c10 : ((smallPart18.drop 10).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c11 : ((smallPart18.drop 11).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c12 : ((smallPart18.drop 12).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c13 : ((smallPart18.drop 13).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c14 : ((smallPart18.drop 14).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c15 : ((smallPart18.drop 15).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c16 : ((smallPart18.drop 16).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c17 : ((smallPart18.drop 17).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c18 : ((smallPart18.drop 18).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_c19 : ((smallPart18.drop 19).take 1).all smallOK = true := by
  decide +kernel

theorem smallPart18_ok : smallPart18.all smallOK = true := by
  have h20 : (smallPart18.drop 20).all smallOK = true := by
    rw [List.drop_eq_nil_of_le (by decide +kernel)]; rfl
  have h19 := list_all_chunk smallPart18 smallOK 19 1 smallPart18_c19 h20
  have h18 := list_all_chunk smallPart18 smallOK 18 1 smallPart18_c18 h19
  have h17 := list_all_chunk smallPart18 smallOK 17 1 smallPart18_c17 h18
  have h16 := list_all_chunk smallPart18 smallOK 16 1 smallPart18_c16 h17
  have h15 := list_all_chunk smallPart18 smallOK 15 1 smallPart18_c15 h16
  have h14 := list_all_chunk smallPart18 smallOK 14 1 smallPart18_c14 h15
  have h13 := list_all_chunk smallPart18 smallOK 13 1 smallPart18_c13 h14
  have h12 := list_all_chunk smallPart18 smallOK 12 1 smallPart18_c12 h13
  have h11 := list_all_chunk smallPart18 smallOK 11 1 smallPart18_c11 h12
  have h10 := list_all_chunk smallPart18 smallOK 10 1 smallPart18_c10 h11
  have h9 := list_all_chunk smallPart18 smallOK 9 1 smallPart18_c9 h10
  have h8 := list_all_chunk smallPart18 smallOK 8 1 smallPart18_c8 h9
  have h7 := list_all_chunk smallPart18 smallOK 7 1 smallPart18_c7 h8
  have h6 := list_all_chunk smallPart18 smallOK 6 1 smallPart18_c6 h7
  have h5 := list_all_chunk smallPart18 smallOK 5 1 smallPart18_c5 h6
  have h4 := list_all_chunk smallPart18 smallOK 4 1 smallPart18_c4 h5
  have h3 := list_all_chunk smallPart18 smallOK 3 1 smallPart18_c3 h4
  have h2 := list_all_chunk smallPart18 smallOK 2 1 smallPart18_c2 h3
  have h1 := list_all_chunk smallPart18 smallOK 1 1 smallPart18_c1 h2
  have h0 := list_all_chunk smallPart18 smallOK 0 1 smallPart18_c0 h1
  simpa using h0

end Q281L
