import Q281L.Assemble
/-! A list-splitting lemma used to check long certificate tables in small `decide +kernel` pieces. -/

namespace Q281L

theorem list_all_chunk {α : Type} (L : List α) (p : α → Bool) (a n : Nat)
    (h1 : ((L.drop a).take n).all p = true)
    (h2 : (L.drop (a + n)).all p = true) : (L.drop a).all p = true := by
  rw [← List.take_append_drop n (L.drop a), List.all_append, h1, List.drop_drop]
  simpa using h2

end Q281L
