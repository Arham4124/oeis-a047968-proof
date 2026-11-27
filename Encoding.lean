import Std

namespace A047968

/-- Positive parts in nonincreasing order represent a partition uniquely. -/
def Valid (xs : List Nat) : Prop :=
  xs.Pairwise (· ≥ ·) ∧ ∀ x ∈ xs, 0 < x

private def marker (n a : Nat) (tail : List Nat) : Nat :=
  n + 1 - (a + tail.sum) - (tail.length + 1)

/-- Lift each part, then insert a marker. The singleton encodes the all-ones
boundary case in which the marker would itself be one. -/
def encode (n : Nat) : List Nat → List Nat
  | [] => []
  | a :: tail =>
    let m := marker n a tail
    if m ≤ 1 then [n + 1]
    else if a < m then m :: (a + 1) :: tail.map Nat.succ
    else (a + 1) :: m :: tail.map Nat.succ

private def decode (n : Nat) : List Nat → List Nat
  | [] => []
  | [_] => List.replicate (n / 2) 1
  | x :: y :: rest =>
    let tail := rest.map Nat.pred
    if (y.pred + tail.sum) ∣ n then y.pred :: tail else x.pred :: tail

private theorem length_le_sum {xs : List Nat} (h : ∀ x ∈ xs, 0 < x) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h₀ := h a (by simp)
    have h₁ := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem replicate_of_sum_eq_length {xs : List Nat} (h : ∀ x ∈ xs, 0 < x)
    (he : xs.sum = xs.length) : xs = List.replicate xs.length 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hpos : ∀ x ∈ xs, 0 < x := fun x hx => h x (by simp [hx])
    have h₀ := h a (by simp)
    have h₁ := length_le_sum hpos
    simp only [List.length_cons, List.sum_cons] at he ⊢
    have ha : a = 1 := by omega
    have hs : xs.sum = xs.length := by omega
    rw [List.replicate_succ, ha]
    exact congrArg (1 :: ·) (ih hpos hs)

private theorem double_le_of_proper {d n : Nat} (h : d ∣ n) (hlt : d < n) :
    d + d ≤ n := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => simp at hlt
  | succ k =>
    cases k with
    | zero => simp at hlt
    | succ k =>
      simp only [Nat.mul_succ]
      omega

private theorem boundary_nondivisor {d n : Nat} (hn : 7 ≤ n) (he : n = d + d) :
    ¬ (d - 1) ∣ n := by
  intro h
  have h' := Nat.dvd_sub h (Nat.dvd_mul_left (d - 1) 2)
  have : n - 2 * (d - 1) = 2 := by omega
  rw [this] at h'
  have := Nat.le_of_dvd (by decide : 0 < 2) h'
  omega

private theorem lift_sum (xs : List Nat) :
    (xs.map Nat.succ).sum = xs.sum + xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

private theorem lower_lift (xs : List Nat) :
    (xs.map Nat.succ).map Nat.pred = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

private theorem two_heads {a b n : Nat} {tail : List Nat}
    (hab : b ≤ a) (hb : 2 ≤ b) (ht : tail.Pairwise (· ≥ ·))
    (hw : ∀ z ∈ tail, 0 < z) (hbelow : ∀ z ∈ tail, z + 1 ≤ b)
    (hs : a + b + tail.sum + tail.length = n + 1) :
    Valid (a :: b :: tail.map Nat.succ) ∧
    (a :: b :: tail.map Nat.succ).sum = n + 1 ∧
    ∀ z ∈ a :: b :: tail.map Nat.succ, 2 ≤ z := by
  have hrest : ∀ z ∈ tail.map Nat.succ, z ≤ b ∧ 2 ≤ z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact ⟨hbelow x hx, by have := hw x hx; omega⟩
  have hbound : ∀ z ∈ a :: b :: tail.map Nat.succ, 2 ≤ z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hb
    exact (hrest z hz).2
  refine ⟨⟨?_, fun z hz => by have := hbound z hz; omega⟩, ?_, hbound⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun z hz => (hrest z hz).1, ?_⟩⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hab
      · exact Nat.le_trans (hrest z hz).1 hab
    · apply List.pairwise_map.mpr
      exact ht.imp (by intro x y h; exact Nat.succ_le_succ h)
  · simp only [List.sum_cons, lift_sum]
    omega

private theorem encoding_properties {n : Nat} {xs : List Nat} (hn : 7 ≤ n)
    (hv : Valid xs) (hd : xs.sum ∣ n) (hlt : xs.sum < n) :
    (Valid (encode n xs) ∧ (encode n xs).sum = n + 1 ∧
      ∀ x ∈ encode n xs, 2 ≤ x) ∧ decode n (encode n xs) = xs := by
  cases xs with
  | nil =>
    simp at hd
    omega
  | cons a tail =>
    have ha : 0 < a := hv.2 a (by simp)
    have ht : ∀ x ∈ tail, 0 < x := fun x hx => hv.2 x (by simp [hx])
    have hlen := length_le_sum ht
    have ⟨hbelow, hsorted⟩ := List.pairwise_cons.mp hv.1
    simp only [List.sum_cons] at hd hlt
    have hn₂ := double_le_of_proper hd hlt
    let m := marker n a tail
    have hm : m = n + 1 - (a + tail.sum) - (tail.length + 1) := rfl
    have ham : a ≤ m := by omega
    have hsum : m + (a + 1) + tail.sum + tail.length = n + 1 := by omega
    by_cases hsmall : m ≤ 1
    · have ha₁ : a = 1 := by omega
      have h₁ : tail.sum = tail.length := by omega
      have h₂ : n / 2 = tail.length + 1 := by omega
      have hrep := replicate_of_sum_eq_length ht h₁
      have henc : encode n (a :: tail) = [n + 1] := by simp [encode, ← show m = marker n a tail from rfl, hsmall]
      rw [henc]
      refine ⟨⟨⟨by simp, by simp⟩, by simp, by simpa using (show 2 ≤ n + 1 by omega)⟩, ?_⟩
      simp only [decode, h₂, List.replicate_succ, ha₁]
      exact congrArg (1 :: ·) hrep.symm
    · by_cases hlarge : a < m
      · have henc : encode n (a :: tail) = m :: (a + 1) :: tail.map Nat.succ := by
          change (if m ≤ 1 then _ else if a < m then _ else _) = _
          simp only [if_neg hsmall, if_pos hlarge]
          rfl
        rw [henc]
        refine ⟨two_heads (by omega) (by omega) hsorted ht
          (fun z hz => Nat.succ_le_succ (hbelow z hz)) hsum, ?_⟩
        simp only [decode, lower_lift, Nat.pred_succ, hd, if_true]
      · have heq : m = a := by omega
        have heven : n = (a + tail.sum) + (a + tail.sum) := by omega
        have h₁ : tail.sum = tail.length := by omega
        have htail : tail = List.replicate tail.length 1 := replicate_of_sum_eq_length ht h₁
        have hbad : ¬ (m.pred + tail.sum) ∣ n := by
          have hx : m.pred + tail.sum = (a + tail.sum) - 1 := by rw [Nat.pred_eq_sub_one]; omega
          rw [hx]
          exact boundary_nondivisor hn heven
        have henc : encode n (a :: tail) = (a + 1) :: m :: tail.map Nat.succ := by
          change (if m ≤ 1 then _ else if a < m then _ else _) = _
          simp only [if_neg hsmall, if_neg hlarge]
          rfl
        rw [henc]
        refine ⟨two_heads (by omega) (by omega) hsorted ht ?_ (by omega), ?_⟩
        · intro z hz
          rw [htail] at hz
          have hz₁ := (List.mem_replicate.mp hz).2
          omega
        · simp only [decode, lower_lift, Nat.pred_succ, if_neg hbad]

theorem encode_spec {n : Nat} {xs : List Nat} (hn : 7 ≤ n) (hv : Valid xs)
    (hd : xs.sum ∣ n) (hlt : xs.sum < n) :
    Valid (encode n xs) ∧ (encode n xs).sum = n + 1 ∧
      ∀ x ∈ encode n xs, 2 ≤ x :=
  (encoding_properties hn hv hd hlt).1

theorem encode_injective {n : Nat} {xs ys : List Nat} (hn : 7 ≤ n)
    (hx : Valid xs) (hxd : xs.sum ∣ n) (hxl : xs.sum < n)
    (hy : Valid ys) (hyd : ys.sum ∣ n) (hyl : ys.sum < n)
    (he : encode n xs = encode n ys) : xs = ys := by
  rw [← (encoding_properties hn hx hxd hxl).2, he,
      (encoding_properties hn hy hyd hyl).2]

end A047968
