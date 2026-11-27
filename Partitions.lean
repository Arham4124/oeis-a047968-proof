import Std

namespace A047968

/-- Enumerate the descending partitions of total weight `n` with parts at most `b`.
A partition either omits the current largest allowed part or starts with that part. -/
private def bounded (b n : Nat) : List (List Nat) :=
  match b, n with
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | b + 1, n + 1 =>
    bounded b (n + 1) ++
      if b ≤ n then (bounded (b + 1) (n - b)).map (List.cons (b + 1)) else []
termination_by b + n

private theorem part_le_sum {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx
      omega

private theorem mem_bounded {b n : Nat} {xs : List Nat} :
    xs ∈ bounded b n ↔ xs.Pairwise (· ≥ ·) ∧
      (∀ x ∈ xs, 0 < x ∧ x ≤ b) ∧ xs.sum = n := by
  induction b, n using bounded.induct generalizing xs with
  | case1 b =>
    cases xs with
    | nil => simp [bounded]
    | cons x xs =>
      simp only [bounded, List.mem_singleton, List.cons_ne_nil, false_iff, not_and]
      intro _ hp hs
      have := (hp x (.head xs)).1
      simp only [List.sum_cons] at hs
      omega
  | case2 n =>
    cases xs with
    | nil => simp [bounded]
    | cons x xs =>
      simp only [bounded, List.not_mem_nil, false_iff, not_and]
      intro _ hp
      have := hp x (.head xs)
      omega
  | case3 b n small large =>
    rw [bounded, List.mem_append, small]
    by_cases h : b ≤ n
    · simp only [if_pos h, List.mem_map]
      constructor
      · rintro (⟨sorted, pos, sum⟩ | ⟨ys, hy, rfl⟩)
        · exact ⟨sorted, fun x hx => ⟨(pos x hx).1, Nat.le_succ_of_le (pos x hx).2⟩, sum⟩
        · obtain ⟨sorted, pos, sum⟩ := (large h).mp hy
          refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (pos x hx).2, sorted⟩, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact pos x hx
          · simp [sum]; omega
      · rintro ⟨sorted, pos, sum⟩
        by_cases hb : ∀ x ∈ xs, x ≤ b
        · exact Or.inl ⟨sorted, fun x hx => ⟨(pos x hx).1, hb x hx⟩, sum⟩
        · right
          cases xs with
          | nil => simp at sum
          | cons x xs =>
            obtain ⟨maximum, tail⟩ := List.pairwise_cons.mp sorted
            have hx : x = b + 1 := by
              have := (pos x (.head xs)).2
              apply Nat.le_antisymm this
              by_cases hxb : x ≤ b
              · exfalso
                apply hb
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy
                · exact hxb
                · exact Nat.le_trans (maximum y hy) hxb
              · omega
            subst x
            refine ⟨xs, (large h).mpr ⟨tail, fun y hy => pos y (.tail _ hy), ?_⟩, rfl⟩
            simp only [List.sum_cons] at sum
            omega
    · simp only [if_neg h, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨s, p, w⟩
        exact ⟨s, fun x hx => ⟨(p x hx).1, Nat.le_succ_of_le (p x hx).2⟩, w⟩
      · rintro ⟨s, p, w⟩
        refine ⟨s, fun x hx => ⟨(p x hx).1, ?_⟩, w⟩
        have := part_le_sum hx
        omega

private theorem nodup_bounded (b n : Nat) : (bounded b n).Nodup := by
  induction b, n using bounded.induct with
  | case1 b => simp [bounded]
  | case2 n => simp [bounded]
  | case3 b n small large =>
    rw [bounded]
    split
    next h =>
      apply List.nodup_append.mpr
      refine ⟨small, ?_, ?_⟩
      · simpa [List.Nodup, List.pairwise_map] using (large h)
      · intro xs hx ys hy eq
        obtain ⟨zs, _, rfl⟩ := List.mem_map.mp hy
        subst xs
        have := ((mem_bounded.mp hx).2.1 _ (.head zs)).2
        omega
    next => simpa using small

/-- Each integer partition is represented by its parts in descending order. -/
def partitions (n : Nat) := bounded n n

theorem mem_partitions {xs : List Nat} {n : Nat} :
    xs ∈ partitions n ↔ xs.Pairwise (· ≥ ·) ∧ (∀ x ∈ xs, 0 < x) ∧ xs.sum = n := by
  rw [partitions, mem_bounded]
  constructor
  · rintro ⟨s, p, w⟩
    exact ⟨s, fun x hx => (p x hx).1, w⟩
  · rintro ⟨s, p, rfl⟩
    exact ⟨s, fun x hx => ⟨p x hx, part_le_sum hx⟩, rfl⟩

theorem nodup_partitions (n : Nat) : (partitions n).Nodup := nodup_bounded n n

end A047968
