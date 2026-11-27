import Partitions
import Encoding

namespace A047968

/-- The ordinary partition number. Parts are listed in weakly decreasing order. -/
def p (n : Nat) : Nat := (partitions n).length

/-- OEIS A047968, the sum of partition numbers over the positive divisors of n. -/
def a (n : Nat) : Nat :=
  ((List.range n).map fun i => if i + 1 ∣ n then p (i + 1) else 0).sum

private def divisorParts (n : Nat) : Nat → List (List Nat)
  | 0 => []
  | b + 1 => divisorParts n b ++ (if b + 1 ∣ n then partitions (b + 1) else [])

private theorem mem_divisorParts {xs : List Nat} {n b : Nat} :
    xs ∈ divisorParts n b ↔ Valid xs ∧ 0 < xs.sum ∧ xs.sum ≤ b ∧ xs.sum ∣ n := by
  induction b with
  | zero => simp [divisorParts]; omega
  | succ b ih =>
    simp only [divisorParts, List.mem_append, ih]
    by_cases h : b + 1 ∣ n
    · simp only [if_pos h, mem_partitions]
      constructor
      · rintro (⟨hv, hp, hb, hd⟩ | ⟨hs, hp, he⟩)
        · exact ⟨hv, hp, by omega, hd⟩
        · exact ⟨⟨hs, hp⟩, by omega, by omega, he ▸ h⟩
      · rintro ⟨hv, hp, hb, hd⟩
        by_cases hlt : xs.sum ≤ b
        · exact Or.inl ⟨hv, hp, hlt, hd⟩
        · exact Or.inr ⟨hv.1, hv.2, by omega⟩
    · simp only [if_neg h, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hv, hp, hb, hd⟩
        exact ⟨hv, hp, by omega, hd⟩
      · rintro ⟨hv, hp, hb, hd⟩
        have hne : xs.sum ≠ b + 1 := fun he => h (he ▸ hd)
        exact ⟨hv, hp, by omega, hd⟩

private theorem nodup_divisorParts (n b : Nat) : (divisorParts n b).Nodup := by
  induction b with
  | zero => exact List.nodup_nil
  | succ b ih =>
    by_cases h : b + 1 ∣ n
    · simp only [divisorParts, if_pos h, List.nodup_append]
      refine ⟨ih, nodup_partitions _, ?_⟩
      rintro xs hxs _ hys rfl
      have hle := (mem_divisorParts.mp hxs).2.2.1
      have he := (mem_partitions.mp hys).2.2
      omega
    · simpa [divisorParts, h] using ih

private theorem length_divisorParts (n b : Nat) :
    (divisorParts n b).length =
      ((List.range b).map fun i => if i + 1 ∣ n then p (i + 1) else 0).sum := by
  induction b with
  | zero => rfl
  | succ b ih =>
    by_cases h : b + 1 ∣ n <;> simp [divisorParts, List.range_succ, h, ih, p]

private def liftPart (n : Nat) (xs : List Nat) : List Nat :=
  if xs.sum = n then xs ++ [1] else encode n xs

private theorem liftPart_spec {n : Nat} (hn : 7 ≤ n) {xs : List Nat}
    (hx : xs ∈ divisorParts n n) :
    Valid (liftPart n xs) ∧ (liftPart n xs).sum = n + 1 := by
  obtain ⟨hv, _, hb, hd⟩ := mem_divisorParts.mp hx
  by_cases he : xs.sum = n
  · simp only [liftPart, if_pos he]
    refine ⟨⟨List.pairwise_append.mpr ⟨hv.1, by simp, ?_⟩, ?_⟩, by simp [he]⟩
    · intro x h y hy
      simp only [List.mem_singleton] at hy
      exact hy ▸ hv.2 x h
    · intro x h
      rcases List.mem_append.mp h with hx | hx
      · exact hv.2 x hx
      · have eq := List.mem_singleton.mp hx
        simp [eq]
  · have hs := encode_spec hn hv hd (by omega)
    simpa only [liftPart, if_neg he] using And.intro hs.1 hs.2.1

private theorem liftPart_inj {n : Nat} (hn : 7 ≤ n) {xs ys : List Nat}
    (hx : xs ∈ divisorParts n n) (hy : ys ∈ divisorParts n n)
    (heq : liftPart n xs = liftPart n ys) : xs = ys := by
  obtain ⟨vx, _, bx, dx⟩ := mem_divisorParts.mp hx
  obtain ⟨vy, _, by', dy⟩ := mem_divisorParts.mp hy
  by_cases ex : xs.sum = n <;> by_cases ey : ys.sum = n
  · simpa [liftPart, ex, ey] using heq
  · simp only [liftPart, if_pos ex, if_neg ey] at heq
    have h1 : 1 ∈ encode n ys := heq ▸ (by simp : 1 ∈ xs ++ [1])
    have := (encode_spec hn vy dy (by omega)).2.2 1 h1
    omega
  · simp only [liftPart, if_neg ex, if_pos ey] at heq
    have h1 : 1 ∈ encode n xs := heq.symm ▸ (by simp : 1 ∈ ys ++ [1])
    have := (encode_spec hn vx dx (by omega)).2.2 1 h1
    omega
  · exact encode_injective hn vx dx (by omega) vy dy (by omega) (by simpa [liftPart, ex, ey] using heq)

/-- For every n greater than six, the next divisor sum is strictly larger. -/
theorem conjecture (n : Nat) (hn : 7 ≤ n) : a n < a (n + 1) := by
  let image := (divisorParts n n).map (liftPart n)
  have hImage : image.Nodup := by
    apply List.pairwise_map.mpr
    exact (nodup_divisorParts n n).imp_of_mem fun hx hy hne he => hne (liftPart_inj hn hx hy he)
  have hFresh : [1] ∉ image := by
    intro h
    obtain ⟨xs, hx, eq⟩ := List.mem_map.mp h
    have hs := (liftPart_spec hn hx).2
    rw [eq] at hs
    simp at hs
    omega
  have hSub : [1] :: image ⊆ divisorParts (n + 1) (n + 1) := by
    intro ys hy
    apply mem_divisorParts.mpr
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [Valid]
    · obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hv, hs⟩ := liftPart_spec hn hx
      exact ⟨hv, by omega, by omega, by rw [hs]; exact Nat.dvd_refl _⟩
  have bound := (List.nodup_cons.mpr ⟨hFresh, hImage⟩).length_le_of_subset hSub
  have h : a n + 1 ≤ a (n + 1) := by simpa [image, length_divisorParts, a] using bound
  omega

/-- The divisor sum is strictly increasing on the entire tail from index seven. -/
theorem strictlyIncreasing {m n : Nat} (hm : 7 ≤ m) (hmn : m < n) : a m < a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n
    · subst n
      exact conjecture m hm
    · exact Nat.lt_trans (ih (by omega)) (conjecture n (by omega))

end A047968
