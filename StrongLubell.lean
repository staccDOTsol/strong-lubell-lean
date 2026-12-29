/-
StrongLubell.lean - Pure Lean 4 (v4.37.1, zero Mathlib, zero sorry) proof of the
Strong Conjecture of arXiv:2612.37543v1 (Formal Conjectures #12705):

  For every integer n >= 4 and every legal family F subseteq 2^{[n]} \ {empty, [n]}
  (i.e. F contains no three pairwise distinct sets A, B, C with
   A proper_subset B, A || C, B || C),

      lambda_n(F) := sum_{X in F} 1 / C(n, |X|)  <=  1 + 1 / C(n, 2),

  with exact equality attained for every n >= 4 by
      F_n^* = {{0}, {1}, {0, 1}} union {[n] \ {j} : 2 <= j < n}.

This improves the weak bound 1 + 1/(n+2) of arXiv:2612.37543v1 to the exact
sharp maximum 1 + 1/C(n, 2) (Theta(n^{-2}) vs Theta(n^{-1}) excess).

Statement uses exact denominator clearing by C(n, 2) * n! (pure Nat, no rounding):
  choose n 2 * sum_{X in F} (fact |X| * fact (n - |X|)) <= (choose n 2 + 1) * fact n.
Dividing both sides by choose n 2 * fact n and using choose_mul_fact yields
  sum_{X in F} 1 / choose n |X| <= 1 + 1 / choose n 2.
-/

namespace StrongLubell

/-! ### Section 0: Small Core List Helpers -/

private theorem sum_map_const_nat {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sum_le_sum_pointwise {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem sum_perm_eq {l1 l2 : List Nat} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

private theorem nodup_flatMap_intro {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hinner : ∀ a ∈ l, (f a).Nodup)
    (hdisj : l.Pairwise (fun a b => ∀ y, y ∈ f a → y ∈ f b → False)) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ⟨_, hrest_nd⟩ := List.nodup_cons.mp hnd
    have ⟨ha_disj, hrest_pw⟩ := List.pairwise_cons.mp hdisj
    simp only [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨hinner a List.mem_cons_self,
      ih hrest_nd (fun b hb => hinner b (List.mem_cons_of_mem a hb)) hrest_pw, ?_⟩
    intro y hya y' hyr heq
    subst heq
    rw [List.mem_flatMap] at hyr
    rcases hyr with ⟨b, hb, hyb⟩
    exact ha_disj b hb y hya hyb

private theorem nodup_map_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih hxs (fun a ha b hb =>
      hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have hxy := hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hfy.symm
    exact hx (hxy ▸ hy)

private theorem take_sub_take_left {α : Type} (l : List α) {i j : Nat} (h : i ≤ j) :
    ∀ x, x ∈ l.take i → x ∈ l.take j := by
  induction l generalizing i j with
  | nil => simp
  | cons y ys ih =>
    cases i with
    | zero => simp
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        intro x hx
        simp only [List.take_succ_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (ih (by omega) x hx')

private theorem nodup_take {α : Type} {l : List α} (hnd : l.Nodup) (i : Nat) :
    (l.take i).Nodup := by
  induction l generalizing i with
  | nil => simp
  | cons y ys ih =>
    cases i with
    | zero => simp
    | succ i' =>
      have ⟨hy, hys⟩ := List.nodup_cons.mp hnd
      simp only [List.take_succ_cons]
      exact List.nodup_cons.mpr ⟨fun h => hy (List.mem_of_mem_take h), ih hys i'⟩

private theorem append_inj_left_eq {α : Type} {a b c d : List α}
    (h : a ++ b = c ++ d) (hl : a.length = c.length) : a = c := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases c with
    | nil => simp at hl
    | cons y ys =>
      have hcons : x :: xs = y :: ys → x = y ∧ xs = ys := fun h => by cases h; exact ⟨rfl, rfl⟩
      simp at h hl
      rw [h.1, ih h.2 hl]

private theorem sum_scale_le {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_scale_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem mul_rearr3 (a b c : Nat) : a * (b * c) = b * (a * c) :=
  Nat.mul_left_comm a b c

/-! ### Section 1: Factorial, Binomial Coefficients, and Elementary Identities -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem choose_eq_zero_of_lt : ∀ n k, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt n k (by omega), choose_eq_zero_of_lt n (k + 1) (by omega)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n, choose_eq_zero_of_lt n (n + 1) (by omega)]

theorem choose_one : ∀ n, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [choose, choose_one n]; omega

theorem choose_mul_fact : ∀ n k, k ≤ n → choose n k * (fact k * fact (n - k)) = fact n
  | 0, 0, _ => rfl
  | 0, k + 1, h => by omega
  | n + 1, 0, _ => by simp [choose, fact]
  | n + 1, k + 1, h => by
    simp only [choose, Nat.add_mul, Nat.succ_sub_succ]
    by_cases hk : k + 1 ≤ n
    · have ih1 := choose_mul_fact n k (by omega)
      have ih2 := choose_mul_fact n (k + 1) hk
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hfk : fact (k + 1) = (k + 1) * fact k := rfl
      have hfn : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        rw [hsub]; rfl
      have h1 : choose n k * (fact (k + 1) * fact (n - k)) =
          (k + 1) * (choose n k * (fact k * fact (n - k))) := by
        rw [hfk, Nat.mul_assoc (k + 1) (fact k) (fact (n - k)), Nat.mul_left_comm]
      have h2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) =
          (n - k) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
        rw [hfn, Nat.mul_left_comm (fact (k + 1)) (n - k), Nat.mul_left_comm]
      rw [h1, ih1, h2, ih2, ← Nat.add_mul]
      have hadd : (k + 1) + (n - k) = n + 1 := by omega
      rw [hadd]; rfl
    · have heq : k = n := by omega
      rw [heq]
      simp [choose_self, choose_eq_zero_of_lt n (n + 1) (by omega), fact]

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  have hm := choose_mul_fact n k h
  have hf := fact_pos n
  rw [← hm] at hf
  exact Nat.pos_of_mul_pos_right hf

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact n (n - k) (by omega)
  have h2 := choose_mul_fact n k h
  have heq : n - (n - k) = k := by omega
  rw [heq, Nat.mul_comm (fact (n - k)) (fact k)] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (n - k))) (h1.trans h2.symm)

theorem choose_two_mul : ∀ n, 2 * choose n 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := choose_two_mul (n + 1)
    have hch : choose (n + 2) 2 = choose (n + 1) 1 + choose (n + 1) 2 := rfl
    rw [hch, choose_one, Nat.mul_add, ih]
    have hs1 : n + 1 - 1 = n := by omega
    have hs2 : n + 2 - 1 = n + 1 := by omega
    rw [hs1, hs2]
    have hmul : (n + 2) * (n + 1) = 2 * (n + 1) + (n + 1) * n := by
      have h1 : (n + 2) * (n + 1) = (n + 1) * (n + 2) := Nat.mul_comm _ _
      rw [h1, Nat.mul_add, Nat.mul_comm (n + 1) 2, Nat.add_comm]
    exact hmul.symm

theorem choose_ge_n {n k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ n - 1) : n ≤ choose n k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [choose]
      by_cases hj : j = 0
      · subst hj
        have hc0 : choose m 0 = 1 := by cases m <;> rfl
        rw [hc0, choose_one]; omega
      · by_cases htop : j + 1 = m
        · rw [htop, choose_self]
          have := ih (k := j) (by omega) (by omega)
          omega
        · have h_l := ih (k := j) (by omega) (by omega)
          have h_r := ih (k := j + 1) (by omega) (by omega)
          omega

theorem choose_ge_choose_two {n k : Nat} (h1 : 2 ≤ k) (h2 : k ≤ n - 2) :
    choose n 2 ≤ choose n k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 4
    · have : k = 2 := by omega
      subst this; exact Nat.le_refl _
    · by_cases hk2 : k = 2
      · subst hk2; exact Nat.le_refl _
      · by_cases hkt : k = m - 1
        · have hs := choose_symm (n := m + 1) (k := 2) (by omega)
          have heq : m + 1 - 2 = m - 1 := by omega
          rw [hkt, ← heq, hs]; exact Nat.le_refl _
        · cases k with
          | zero => omega
          | succ j =>
            have hL := ih (k := j) (by omega) (by omega)
            have h1' : choose m 1 ≤ choose m j := by
              rw [choose_one]
              exact choose_ge_n (by omega) (by omega)
            have h2' : choose m 2 ≤ choose m (j + 1) := ih (k := j + 1) (by omega) (by omega)
            have hch1 : choose (m + 1) 2 = choose m 1 + choose m 2 := rfl
            have hch2 : choose (m + 1) (j + 1) = choose m j + choose m (j + 1) := rfl
            rw [hch1, hch2]
            omega

/-! ### Section 2: Boundary, Middle-Block, and Charged-Block Binomial Inequalities -/

private theorem choose_succ_mul (m k : Nat) (hk : k ≤ m) :
    choose (m + 1) k * (m + 1 - k) = choose m k * (m + 1) := by
  have h1 := choose_mul_fact (m + 1) k (by omega)
  have h2 := choose_mul_fact m k hk
  have hfm : fact (m + 1) = (m + 1) * fact m := rfl
  have hfs : fact (m + 1 - k) = (m + 1 - k) * fact (m - k) := by
    have : m + 1 - k = (m - k) + 1 := by omega
    rw [this]; rfl
  rw [hfs, hfm] at h1
  have hL : choose (m + 1) k * (m + 1 - k) * (fact k * fact (m - k)) =
      choose (m + 1) k * (fact k * ((m + 1 - k) * fact (m - k))) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hR : choose m k * (m + 1) * (fact k * fact (m - k)) =
      (m + 1) * (choose m k * (fact k * fact (m - k))) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (m - k)))
    (by rw [hL, h1, hR, h2])

private theorem step_right_le {n s t k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (h : n * choose s t ≤ s * choose n k) :
    (n + 1) * choose s t ≤ s * choose (n + 1) k := by
  have hstep := choose_succ_mul n k hkn
  have hmul : (n + 1) * choose s t * n ≤ s * choose (n + 1) k * n := by
    calc (n + 1) * choose s t * n
        = (n + 1) * (n * choose s t) := by
            rw [Nat.mul_assoc, Nat.mul_comm (choose s t) n, Nat.mul_left_comm]
      _ ≤ (n + 1) * (s * choose n k) := Nat.mul_le_mul_left _ h
      _ = s * (choose n k * (n + 1)) := by
            rw [Nat.mul_left_comm, Nat.mul_comm (n + 1) (choose n k)]
      _ = s * (choose (n + 1) k * (n + 1 - k)) := by rw [hstep]
      _ = s * choose (n + 1) k * (n + 1 - k) := by rw [Nat.mul_assoc]
      _ ≤ s * choose (n + 1) k * n := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- For 1 <= k <= b <= n, n * C(b, k) <= b * C(n, k). -/
theorem boundary_choose_le {n b k : Nat} (hk : 1 ≤ k) (hb : k ≤ b) (hbn : b ≤ n) :
    n * choose b k ≤ b * choose n k := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hbm : b = m + 1
    · rw [hbm]; exact Nat.le_refl _
    · exact step_right_le hk (by omega) (ih (by omega))

/-- Base case of Lemma 2: (s + 2) * C(s, t) <= s * C(s + 2, t + 1) for s >= 2, 1 <= t <= s - 1. -/
private theorem mid_base {s t : Nat} (hs : 2 ≤ s) (ht1 : 1 ≤ t) (ht2 : t ≤ s - 1) :
    (s + 2) * choose s t ≤ s * choose (s + 2) (t + 1) := by
  have hrel : choose (s + 2) (t + 1) * ((t + 1) * (s - t + 1)) =
      (s + 2) * (s + 1) * choose s t := by
    have h1 := choose_mul_fact (s + 2) (t + 1) (by omega)
    have h2 := choose_mul_fact s t (by omega)
    have hf1 : fact (s + 2) = (s + 2) * ((s + 1) * fact s) := rfl
    have hf2 : fact (t + 1) = (t + 1) * fact t := rfl
    have hf3 : fact (s + 2 - (t + 1)) = (s - t + 1) * fact (s - t) := by
      have : s + 2 - (t + 1) = (s - t) + 1 := by omega
      rw [this]; rfl
    rw [hf1, hf2, hf3] at h1
    have hL : choose (s + 2) (t + 1) * ((t + 1) * (s - t + 1)) * (fact t * fact (s - t)) =
        choose (s + 2) (t + 1) * ((t + 1) * fact t * ((s - t + 1) * fact (s - t))) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hR : (s + 2) * (s + 1) * choose s t * (fact t * fact (s - t)) =
        (s + 2) * ((s + 1) * (choose s t * (fact t * fact (s - t)))) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos t) (fact_pos (s - t)))
      (by rw [hL, h1, hR, h2])
  have h4amgm : ∀ x y : Nat, 4 * (x * y) ≤ (x + y) * (x + y) := by
    intro x y
    have haux : ∀ a d : Nat, 4 * (a * (a + d)) ≤ (a + (a + d)) * (a + (a + d)) := by
      intro a d
      have hL : 4 * (a * (a + d)) = 4 * (a * a) + 4 * (a * d) := by
        rw [Nat.mul_add, Nat.mul_add]
      have hR : (a + (a + d)) * (a + (a + d)) = 4 * (a * a) + 4 * (a * d) + d * d := by
        have h2a : a + (a + d) = 2 * a + d := by omega
        rw [h2a, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have a1 : 2 * a * (2 * a) = 4 * (a * a) := by
          calc 2 * a * (2 * a) = 2 * (a * (2 * a)) := Nat.mul_assoc 2 a (2 * a)
            _ = 2 * (2 * (a * a)) := by rw [Nat.mul_left_comm a 2 a]
            _ = 4 * (a * a) := by rw [← Nat.mul_assoc]
        have a2 : 2 * a * d = 2 * (a * d) := Nat.mul_assoc 2 a d
        have a3 : d * (2 * a) = 2 * (a * d) := by
          rw [Nat.mul_comm d (2 * a), Nat.mul_assoc]
        rw [a1, a2, a3]; omega
      rw [hL, hR]; omega
    by_cases hle : x ≤ y
    · have hy : y = x + (y - x) := by omega
      rw [hy]; exact haux x (y - x)
    · have hx : x = y + (x - y) := by omega
      rw [hx, Nat.mul_comm (y + (x - y)) y, Nat.add_comm (y + (x - y)) y]
      exact haux y (x - y)
  have hsum : (t + 1) + (s - t + 1) = s + 2 := by omega
  have h4s : (s + 2) * (s + 2) ≤ 4 * (s * (s + 1)) := by
    let u := s - 2
    have hsu : s = u + 2 := by omega
    rw [hsu]
    have hL : (u + 2 + 2) * (u + 2 + 2) = u * u + 8 * u + 16 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have hR : 4 * ((u + 2) * (u + 2 + 1)) = 4 * (u * u) + 20 * u + 24 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [hL, hR]; omega
  have hquad : (t + 1) * (s - t + 1) ≤ s * (s + 1) := by
    have h1 := h4amgm (t + 1) (s - t + 1)
    rw [hsum] at h1
    omega
  have hDpos : 0 < (t + 1) * (s - t + 1) := Nat.mul_pos (by omega) (by omega)
  have hmul : (s + 2) * choose s t * ((t + 1) * (s - t + 1)) ≤
      s * choose (s + 2) (t + 1) * ((t + 1) * (s - t + 1)) := by
    calc (s + 2) * choose s t * ((t + 1) * (s - t + 1))
        ≤ (s + 2) * choose s t * (s * (s + 1)) := Nat.mul_le_mul_left _ hquad
      _ = s * ((s + 2) * (s + 1) * choose s t) := by
            simp only [Nat.mul_assoc, Nat.mul_comm]
      _ = s * (choose (s + 2) (t + 1) * ((t + 1) * (s - t + 1))) := by rw [hrel]
      _ = s * choose (s + 2) (t + 1) * ((t + 1) * (s - t + 1)) := by rw [Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul hDpos

/-- Lemma 2: For every multi-set middle block (a >= 1, s >= 2, a + s <= n - 1,
    1 <= t <= s - 1), n * C(s, t) <= s * C(n, a + t). -/
theorem middle_multiset_choose_le {n a s t : Nat}
    (ha : 1 ≤ a) (hs : 2 ≤ s) (hb : a + s ≤ n - 1) (ht1 : 1 ≤ t) (ht2 : t ≤ s - 1) :
    n * choose s t ≤ s * choose n (a + t) := by
  have hright : ∀ c : Nat, (s + 2 + c) * choose s t ≤ s * choose (s + 2 + c) (t + 1) := by
    intro c
    induction c with
    | zero => exact mid_base hs ht1 ht2
    | succ c ih => exact step_right_le (by omega) (by show t + 1 ≤ s + 2 + c; omega) ih
  have hleft : ∀ d m : Nat, s + 2 + d ≤ m →
      m * choose s t ≤ s * choose m (t + 1 + d) := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have heq : m = s + 2 + (m - (s + 2)) := by omega
      rw [heq]
      exact hright (m - (s + 2))
    | succ d ih =>
      intro m hm
      cases m with
      | zero => omega
      | succ m' =>
        have ih' := ih m' (by omega)
        let k := t + 1 + d
        have hstep : m' * choose s (s - t) ≤ s * choose m' (m' - k) := by
          rw [choose_symm (by omega), choose_symm (by omega)]
          exact ih'
        have hup := step_right_le (n := m') (s := s) (t := s - t) (k := m' - k)
          (by omega) (by omega) hstep
        rw [choose_symm (by omega)] at hup
        have hsym := choose_symm (n := m' + 1) (k := m' - k) (by omega)
        have hk_eq : m' + 1 - (m' - k) = k + 1 := by omega
        rw [hk_eq] at hsym
        rw [← hsym] at hup
        exact hup
  have hres := hleft (a - 1) n (by omega)
  have hat : t + 1 + (a - 1) = a + t := by omega
  rw [hat] at hres
  exact hres

/-- Vandermonde lower bound: C(s, t) * C(m, a) <= C(s + m, t + a). -/
theorem choose_mul_choose_le : ∀ s m t a : Nat,
    choose s t * choose m a ≤ choose (s + m) (t + a)
  | _, 0, _, 0 => by simp [choose]
  | _, 0, _, _ + 1 => by simp [choose]
  | s, m + 1, t, 0 => by
    have h := choose_mul_choose_le s m t 0
    simp only [choose, Nat.mul_one, Nat.add_zero] at h ⊢
    have hsm : s + (m + 1) = (s + m) + 1 := by omega
    rw [hsm]
    cases t with
    | zero => simp [choose]
    | succ t' =>
      simp only [choose]
      omega
  | s, m + 1, t, a + 1 => by
    have h1 := choose_mul_choose_le s m t a
    have h2 := choose_mul_choose_le s m t (a + 1)
    have hsm : s + (m + 1) = (s + m) + 1 := by omega
    have hta : t + (a + 1) = (t + a) + 1 := by omega
    rw [hsm, hta]
    simp only [choose, Nat.mul_add]
    exact Nat.add_le_add h1 h2

/-- Lemma 3 (numeric core): for s >= 2, m >= 4, n = s + m,
      n * (C(n, 2) + C(m, 2)) <= s * C(m, 2) * C(n, 2). -/
theorem charged_main_le {s m : Nat} (hs : 2 ≤ s) (hm : 4 ≤ m) :
    (s + m) * (choose (s + m) 2 + choose m 2) ≤ s * choose m 2 * choose (s + m) 2 := by
  let n := s + m
  have hcore : 2 * s + 4 * m ≤ s * m * (m - 1) := by
    let u := s - 2
    let v := m - 4
    have hsu : s = u + 2 := by omega
    have hmv : m = v + 4 := by omega
    have hmv1 : m - 1 = v + 3 := by omega
    rw [hsu, hmv]
    have hvsub : v + 4 - 1 = v + 3 := by omega
    rw [hvsub]
    have hexp : (u + 2) * (v + 4) * (v + 3) =
        u * v * v + 7 * (u * v) + 12 * u + 2 * (v * v) + 14 * v + 24 := by
      have ha : (u + 2) * (v + 4) = u * v + 4 * u + 2 * v + 8 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [ha]
      simp only [Nat.add_mul, Nat.mul_add]
      have h2 : 4 * u * v = 4 * (u * v) := Nat.mul_assoc 4 u v
      have h3 : 2 * v * v = 2 * (v * v) := Nat.mul_assoc 2 v v
      have h4 : u * v * 3 = 3 * (u * v) := Nat.mul_comm _ 3
      rw [h2, h3, h4]; omega
    rw [hexp]; omega
  have hkey : 2 * n * (n - 1) + 2 * m * (m - 1) ≤ s * m * (m - 1) * (n - 1) := by
    calc 2 * n * (n - 1) + 2 * m * (m - 1)
        = 2 * (s + m) * (n - 1) + 2 * m * (m - 1) := rfl
      _ ≤ 2 * (s + m) * (n - 1) + 2 * m * (n - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (2 * m) (by omega)) _
      _ = (2 * s + 4 * m) * (n - 1) := by
          simp only [Nat.mul_add, Nat.add_mul]
          have : 2 * m * (n - 1) + 2 * m * (n - 1) = 4 * m * (n - 1) := by
            rw [← Nat.add_mul]
            have h4m : 2 * m + 2 * m = 4 * m := by omega
            rw [h4m]
          omega
      _ ≤ s * m * (m - 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) hcore
  have h4 : 4 * (n * (choose n 2 + choose m 2)) ≤ 4 * (s * choose m 2 * choose n 2) := by
    have hL : 4 * (n * (choose n 2 + choose m 2)) =
        n * (2 * (2 * choose n 2) + 2 * (2 * choose m 2)) := by
      have ha4 : ∀ x : Nat, 4 * x = 2 * (2 * x) := fun x => by omega
      rw [Nat.mul_left_comm 4 n _, Nat.mul_add, Nat.mul_add, ha4, ha4]
      exact (Nat.mul_add _ _ _).symm
    have hR : 4 * (s * choose m 2 * choose n 2) =
        s * (2 * choose m 2) * (2 * choose n 2) := by
      calc 4 * (s * choose m 2 * choose n 2)
          = 4 * (s * (choose m 2 * choose n 2)) := by rw [Nat.mul_assoc s]
        _ = s * (4 * (choose m 2 * choose n 2)) := Nat.mul_left_comm 4 s _
        _ = s * (2 * (2 * (choose m 2 * choose n 2))) := by
            congr 1; omega
        _ = s * ((2 * choose m 2) * (2 * choose n 2)) := by
            congr 1
            rw [Nat.mul_left_comm 2 (choose m 2) (choose n 2), Nat.mul_assoc]
        _ = s * (2 * choose m 2) * (2 * choose n 2) := (Nat.mul_assoc _ _ _).symm
    rw [hL, hR, choose_two_mul n, choose_two_mul m]
    have hLn : n * (2 * (n * (n - 1)) + 2 * (m * (m - 1))) =
        n * (2 * n * (n - 1) + 2 * m * (m - 1)) := by
      simp only [Nat.mul_assoc]
    have hRn : s * (m * (m - 1)) * (n * (n - 1)) =
        n * (s * m * (m - 1) * (n - 1)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hLn, hRn]
    exact Nat.mul_le_mul_left n hkey
  exact Nat.le_of_mul_le_mul_left h4 (by decide)

/-! ### Section 3: Pure-List Finite Sets and Legal Families -/

abbrev SetN := List Nat

def isSub (a b : SetN) : Bool := a.all (fun x => b.contains x)

theorem isSub_iff {a b : SetN} : isSub a b = true ↔ ∀ x, x ∈ a → x ∈ b := by
  simp [isSub, List.all_eq_true, List.contains_eq_mem]

def eqSet (a b : SetN) : Prop := (∀ x, x ∈ a → x ∈ b) ∧ (∀ x, x ∈ b → x ∈ a)

def properSub (a b : SetN) : Prop := (∀ x, x ∈ a → x ∈ b) ∧ ¬ (∀ x, x ∈ b → x ∈ a)

def incomp (a b : SetN) : Prop := ¬ (∀ x, x ∈ a → x ∈ b) ∧ ¬ (∀ x, x ∈ b → x ∈ a)

theorem length_le_of_sub {a b : SetN} (ha : a.Nodup) (h : ∀ x, x ∈ a → x ∈ b) :
    a.length ≤ b.length :=
  ha.length_le_of_subset h

theorem eqSet_of_sub_length {a b : SetN} (ha : a.Nodup) (h : ∀ x, x ∈ a → x ∈ b)
    (hlen : a.length = b.length) : eqSet a b := by
  refine ⟨h, ?_⟩
  intro x hxb
  refine Classical.byContradiction fun hxa => ?_
  have hnd : (x :: a).Nodup := List.nodup_cons.mpr ⟨hxa, ha⟩
  have hle' : (x :: a).length ≤ b.length := hnd.length_le_of_subset (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hya
    · exact hxb
    · exact h y hya)
  simp at hle'; omega

theorem length_lt_of_properSub {a b : SetN} (ha : a.Nodup) (hp : properSub a b) :
    a.length < b.length := by
  have hle := ha.length_le_of_subset hp.1
  refine Classical.byContradiction fun h => ?_
  exact hp.2 (eqSet_of_sub_length ha hp.1 (by omega)).2

def isValidSet (n : Nat) (X : SetN) : Prop :=
  X.Nodup ∧ (∀ x ∈ X, x < n) ∧ 1 ≤ X.length ∧ X.length < n

/-- A legal family F subseteq 2^{[n]} \ {empty, [n]} with distinct subsets and no
    induced (A properSub B) || C triple. -/
def isLegal (n : Nat) (F : List SetN) : Prop :=
  (∀ X ∈ F, isValidSet n X) ∧
  F.Pairwise (fun a b => ¬ eqSet a b) ∧
  (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, properSub A B → incomp A C → incomp B C → False)

def lubellSum (n : Nat) (F : List SetN) : Nat :=
  (F.map (fun X => fact X.length * fact (n - X.length))).sum

theorem lubellSum_append (n : Nat) (F G : List SetN) :
    lubellSum n (F ++ G) = lubellSum n F + lubellSum n G := by
  simp [lubellSum, List.map_append, List.sum_append]

theorem lubellSum_perm {n : Nat} {F G : List SetN} (h : F.Perm G) :
    lubellSum n F = lubellSum n G :=
  sum_perm_eq (h.map _)

/-! ### Section 4: Pure-Nat LYM Inequality via Permutation-Prefix Injection -/

def allPerms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (allPerms xs).flatMap (fun p =>
      (List.range (p.length + 1)).map (fun i => p.take i ++ x :: p.drop i))

private theorem length_insertAt (x : Nat) (p : List Nat) (i : Nat) (hi : i ≤ p.length) :
    (p.take i ++ x :: p.drop i).length = p.length + 1 := by
  simp [List.length_take, List.length_drop]; omega

private theorem perm_insertAt (x : Nat) (p : List Nat) (i : Nat) :
    (p.take i ++ x :: p.drop i).Perm (x :: p) := by
  have h1 : (p.take i ++ x :: p.drop i).Perm (x :: (p.take i ++ p.drop i)) :=
    List.perm_middle
  rw [List.take_append_drop] at h1
  exact h1

private theorem allPerms_length_elem : ∀ (U p : List Nat), p ∈ allPerms U → p.length = U.length
  | [], p, hp => by simp [allPerms] at hp; subst hp; rfl
  | x :: xs, p, hp => by
    simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨q, hq, i, hi, rfl⟩
    have ih := allPerms_length_elem xs q hq
    rw [length_insertAt x q i (by omega), ih]; rfl

private theorem allPerms_perm : ∀ (U p : List Nat), p ∈ allPerms U → p.Perm U
  | [], p, hp => by simp [allPerms] at hp; subst hp; exact List.Perm.nil
  | x :: xs, p, hp => by
    simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨q, hq, i, _, rfl⟩
    exact (perm_insertAt x q i).trans ((allPerms_perm xs q hq).cons x)

private theorem insertAt_inj (x : Nat) (p : List Nat) (hx : x ∉ p) {i j : Nat}
    (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.take i ++ x :: p.drop i = p.take j ++ x :: p.drop j) : i = j := by
  induction p generalizing i j with
  | nil => simp at hi hj; omega
  | cons y ys ih =>
    have hy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp at heq
        exact False.elim (hy heq.1)
    | succ i' =>
      cases j with
      | zero =>
        simp at heq
        exact False.elim (hy heq.1.symm)
      | succ j' =>
        simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.cons.injEq,
          true_and] at heq
        exact congrArg Nat.succ (ih hxs (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem erase_insertAt (x : Nat) (p : List Nat) (hx : x ∉ p) (i : Nat) :
    (p.take i ++ x :: p.drop i).erase x = p := by
  have hnot : x ∉ p.take i := fun h => hx (List.mem_of_mem_take h)
  rw [List.erase_append]
  have h2 : ¬ (x ∈ p.take i) := hnot
  simp [h2, List.erase_cons_head, List.take_append_drop]

private theorem allPerms_length : ∀ (U : List Nat), (allPerms U).length = fact U.length
  | [] => rfl
  | x :: xs => by
    simp only [allPerms, List.length_flatMap, List.length_map, List.length_range]
    have hmap : (allPerms xs).map (fun p => p.length + 1) =
        (allPerms xs).map (fun _ => xs.length + 1) := by
      apply List.map_congr_left
      intro p hp
      rw [allPerms_length_elem xs p hp]
    rw [hmap, sum_map_const_nat, allPerms_length xs, Nat.mul_comm]
    rfl

private theorem allPerms_nodup : ∀ (U : List Nat), U.Nodup → (allPerms U).Nodup
  | [], _ => by simp [allPerms]
  | x :: xs, hnd => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    have ih := allPerms_nodup xs hxs
    simp only [allPerms]
    refine nodup_flatMap_intro ih ?_ ?_
    · intro p hp
      have hxp : x ∉ p := fun h => hx ((allPerms_perm xs p hp).mem_iff.mp h)
      refine nodup_map_on List.nodup_range ?_
      intro i hi j hj heq
      rw [List.mem_range] at hi hj
      exact insertAt_inj x p hxp (by omega) (by omega) heq
    · refine List.Pairwise.imp_of_mem (fun {p q} hp hq hpq r hrp hrq => ?_) ih
      simp only [List.mem_map, List.mem_range] at hrp hrq
      rcases hrp with ⟨i, _, rfl⟩
      rcases hrq with ⟨j, _, heq⟩
      have hxp : x ∉ p := fun h => hx ((allPerms_perm xs p hp).mem_iff.mp h)
      have hxq : x ∉ q := fun h => hx ((allPerms_perm xs q hq).mem_iff.mp h)
      have := congrArg (fun l => l.erase x) heq
      rw [erase_insertAt x p hxp i, erase_insertAt x q hxq j] at this
      exact hpq this.symm

private theorem perm_mem_allPerms : ∀ (U p : List Nat), p.Perm U → p ∈ allPerms U
  | [], p, hp => by simp [allPerms, hp.eq_nil]
  | x :: xs, p, hp => by
    have hxp : x ∈ p := hp.mem_iff.mpr List.mem_cons_self
    rcases List.append_of_mem hxp with ⟨l1, l2, rfl⟩
    have hrest : (l1 ++ l2).Perm xs :=
      (List.perm_middle.symm.trans hp).cons_inv
    simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨l1 ++ l2, perm_mem_allPerms xs (l1 ++ l2) hrest, l1.length, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · simp

def prefixFor (X p : SetN) : Bool := isSub X (p.take X.length)

def diffList (U X : SetN) : SetN := U.filter (fun x => !X.contains x)

private theorem diffList_nodup {U X : SetN} (hU : U.Nodup) : (diffList U X).Nodup :=
  hU.filter _

private theorem diffList_mem_iff {U X : SetN} {x : Nat} :
    x ∈ diffList U X ↔ x ∈ U ∧ x ∉ X := by
  simp [diffList, List.mem_filter, List.contains_eq_mem]

private theorem perm_append_diff {U X : SetN} (hU : U.Nodup) (hX : X.Nodup)
    (hsub : ∀ x, x ∈ X → x ∈ U) : (X ++ diffList U X).Perm U := by
  have hnd : (X ++ diffList U X).Nodup := by
    refine List.nodup_append.mpr ⟨hX, diffList_nodup hU, ?_⟩
    intro x hx y hd heq
    subst heq
    exact (diffList_mem_iff.mp hd).2 hx
  exact (List.perm_ext_iff_of_nodup hnd hU).mpr fun x => by
    rw [List.mem_append, diffList_mem_iff]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact hsub x h
      · exact h
    · intro hxU
      by_cases hx : x ∈ X
      · exact Or.inl hx
      · exact Or.inr ⟨hxU, hx⟩

private theorem diffList_length {U X : SetN} (hU : U.Nodup) (hX : X.Nodup)
    (hsub : ∀ x, x ∈ X → x ∈ U) : (diffList U X).length = U.length - X.length := by
  have := (perm_append_diff hU hX hsub).length_eq
  rw [List.length_append] at this
  omega

private theorem countP_prefix_ge {U X : SetN} (hU : U.Nodup) (hX : X.Nodup)
    (hsub : ∀ x, x ∈ X → x ∈ U) :
    fact X.length * fact (U.length - X.length) ≤
    (allPerms U).countP (prefixFor X) := by
  let D := diffList U X
  let prod : List (List Nat) :=
    (allPerms X).flatMap (fun p1 => (allPerms D).map (fun p2 => p1 ++ p2))
  have hprod_len : prod.length = fact X.length * fact (U.length - X.length) := by
    simp only [prod, List.length_flatMap, List.length_map]
    have hc : (allPerms X).map (fun _ => (allPerms D).length) =
        (allPerms X).map (fun _ => fact (U.length - X.length)) := by
      apply List.map_congr_left
      intro _ _
      rw [allPerms_length D, diffList_length hU hX hsub]
    rw [hc, sum_map_const_nat, allPerms_length X]
  have hprod_nd : prod.Nodup := by
    refine nodup_flatMap_intro (allPerms_nodup X hX) ?_ ?_
    · intro p1 _
      exact nodup_map_on (allPerms_nodup D (diffList_nodup hU))
        (fun p2 _ q2 _ h => List.append_cancel_left h)
    · refine List.Pairwise.imp_of_mem (fun {p1 q1} hp1 hq1 hne r hr1 hr2 => ?_) (allPerms_nodup X hX)
      simp only [List.mem_map] at hr1 hr2
      rcases hr1 with ⟨p2, _, rfl⟩
      rcases hr2 with ⟨q2, _, heq⟩
      have hl : p1.length = q1.length := by
        rw [allPerms_length_elem X p1 hp1, allPerms_length_elem X q1 hq1]
      exact hne (append_inj_left_eq heq.symm hl)
  have hprod_sub : ∀ p ∈ prod, p ∈ (allPerms U).filter (prefixFor X) := by
    intro p hp
    simp only [prod, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨p1, hp1, p2, hp2, rfl⟩
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · apply perm_mem_allPerms
      exact ((allPerms_perm X p1 hp1).append (allPerms_perm D p2 hp2)).trans
        (perm_append_diff hU hX hsub)
    · rw [prefixFor, isSub_iff]
      intro x hx
      have hU' := (perm_append_diff hU hX hsub).length_eq
      rw [List.length_append] at hU'
      have hl : p1.length = X.length := allPerms_length_elem X p1 hp1
      rw [← hl, List.take_left]
      exact (allPerms_perm X p1 hp1).mem_iff.mpr hx
  have hle : prod.length ≤ ((allPerms U).filter (prefixFor X)).length :=
    hprod_nd.length_le_of_subset hprod_sub
  rw [hprod_len] at hle
  simpa [List.countP_eq_length_filter] using hle

private theorem sum_countP_le_length {α β : Type} (A : List α) (P : List β) (f : α → β → Bool)
    (hdisj : A.Pairwise (fun a b => ∀ p ∈ P, f a p = true → f b p = true → False)) :
    (A.map (fun a => P.countP (f a))).sum ≤ P.length := by
  induction A generalizing P with
  | nil => simp
  | cons a rest ih =>
    have ⟨ha, hrest⟩ := List.pairwise_cons.mp hdisj
    have hsplit : (P.filter (fun p => !f a p)).length + P.countP (f a) = P.length := by
      have h1 := List.countP_eq_length_filter (l := P) (p := f a)
      have h2 := length_filter_add_not P (f a)
      rw [h1]; omega
    have hrest_eq : ∀ b ∈ rest, P.countP (f b) = (P.filter (fun p => !f a p)).countP (f b) := by
      intro b hb
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro p hp
      cases hfa : f a p <;> cases hfb : f b p
      · simp
      · simp
      · simp
      · exact False.elim (ha b hb p hp hfa hfb)
    have hmap : rest.map (fun b => P.countP (f b)) =
        rest.map (fun b => (P.filter (fun p => !f a p)).countP (f b)) :=
      List.map_congr_left hrest_eq
    have hdisj' : rest.Pairwise (fun x y => ∀ p ∈ P.filter (fun p => !f a p),
        f x p = true → f y p = true → False) :=
      hrest.imp fun h p hp => h p (List.mem_filter.mp hp).1
    have hih := ih (P.filter (fun p => !f a p)) hdisj'
    simp only [List.map_cons, List.sum_cons, hmap]
    omega

/-- Pure-Nat LYM inequality: for any antichain A of nodup subsets of a nodup ground set U,
    sum_{X in A} |X|! * (|U| - |X|)! <= |U|!. -/
theorem lym_nat (U : SetN) (A : List SetN) (hU : U.Nodup)
    (hvalid : ∀ X ∈ A, X.Nodup ∧ (∀ x, x ∈ X → x ∈ U))
    (hanti : A.Pairwise incomp) :
    (A.map (fun X => fact X.length * fact (U.length - X.length))).sum ≤ fact U.length := by
  have h1 : (A.map (fun X => fact X.length * fact (U.length - X.length))).sum ≤
      (A.map (fun X => (allPerms U).countP (prefixFor X))).sum :=
    sum_le_sum_pointwise A _ _ fun X hX => countP_prefix_ge hU (hvalid X hX).1 (hvalid X hX).2
  have hdisj_mem : ∀ X ∈ A, ∀ Y ∈ A, incomp X Y →
      ∀ p ∈ allPerms U, prefixFor X p = true → prefixFor Y p = true → False := by
    intro X hXA Y hYA hinc p hp hX hY
    rw [prefixFor, isSub_iff] at hX hY
    have hplen : p.length = U.length := allPerms_length_elem U p hp
    have hXlen : X.length ≤ p.length := by
      rw [hplen]; exact length_le_of_sub (hvalid X hXA).1 (hvalid X hXA).2
    have hYlen : Y.length ≤ p.length := by
      rw [hplen]; exact length_le_of_sub (hvalid Y hYA).1 (hvalid Y hYA).2
    by_cases hlen : X.length ≤ Y.length
    · have hYeq : eqSet Y (p.take Y.length) :=
        eqSet_of_sub_length (hvalid Y hYA).1 hY (by rw [List.length_take]; omega)
      exact hinc.1 (fun x hx => hYeq.2 x (take_sub_take_left p hlen x (hX x hx)))
    · have hXeq : eqSet X (p.take X.length) :=
        eqSet_of_sub_length (hvalid X hXA).1 hX (by rw [List.length_take]; omega)
      exact hinc.2 (fun x hx => hXeq.2 x (take_sub_take_left p (by omega) x (hY x hx)))
  have hdisj : A.Pairwise (fun X Y => ∀ p ∈ allPerms U,
      prefixFor X p = true → prefixFor Y p = true → False) := by
    have haux : ∀ L : List SetN,
        (∀ X ∈ L, X ∈ A) → L.Pairwise incomp →
        L.Pairwise (fun X Y => ∀ p ∈ allPerms U,
          prefixFor X p = true → prefixFor Y p = true → False) := by
      intro L hLA hLanti
      induction L with
      | nil => exact List.Pairwise.nil
      | cons X rest ih =>
        have ⟨hX, hrest⟩ := List.pairwise_cons.mp hLanti
        refine List.pairwise_cons.mpr ⟨?_, ih (fun Z hZ => hLA Z (List.mem_cons_of_mem X hZ)) hrest⟩
        intro Y hY
        exact hdisj_mem X (hLA X List.mem_cons_self) Y (hLA Y (List.mem_cons_of_mem X hY)) (hX Y hY)
    exact haux A (fun _ h => h) hanti
  have h2 := sum_countP_le_length A (allPerms U) prefixFor hdisj
  rw [allPerms_length U] at h2
  omega

/-! ### Section 5: Chain-of-Antichains Decomposition for Legal Families -/

/-- A list of nonempty antichains strictly ordered by proper subset. -/
def isOrderedBlocks (blocks : List (List SetN)) : Prop :=
  (∀ B ∈ blocks, B ≠ [] ∧ B.Pairwise incomp) ∧
  blocks.Pairwise (fun B1 B2 => ∀ X ∈ B1, ∀ Y ∈ B2, properSub X Y)

private theorem incomp_trans_of_no_triple {X Y Z : SetN}
    (hno : ∀ A ∈ [X, Y, Z], ∀ B ∈ [X, Y, Z], ∀ C ∈ [X, Y, Z],
      properSub A B → incomp A C → incomp B C → False)
    (hxy : incomp X Y) (hyz : incomp Y Z) (hneq : ¬ eqSet X Z) : incomp X Z := by
  constructor
  · intro hxz
    exact hno X (by simp) Z (by simp) Y (by simp)
      ⟨hxz, fun hzx => hneq ⟨hxz, hzx⟩⟩ hxy ⟨hyz.2, hyz.1⟩
  · intro hzx
    exact hno Z (by simp) X (by simp) Y (by simp)
      ⟨hzx, fun hxz => hneq ⟨hxz, hzx⟩⟩ ⟨hyz.2, hyz.1⟩ hxy

private theorem insert_into_blocks (X : SetN) (blocks : List (List SetN))
    (hord : isOrderedBlocks blocks)
    (hdist : ∀ B ∈ blocks, ∀ Y ∈ B, ¬ eqSet X Y)
    (hno : ∀ A ∈ X :: blocks.flatten, ∀ B ∈ X :: blocks.flatten,
      ∀ C ∈ X :: blocks.flatten, properSub A B → incomp A C → incomp B C → False) :
    ∃ blocks', isOrderedBlocks blocks' ∧ blocks'.flatten.Perm (X :: blocks.flatten) := by
  induction blocks with
  | nil =>
    exact ⟨[[X]], ⟨fun B hB => by simp at hB; subst hB; exact ⟨by simp, by simp⟩,
      by simp⟩, by simp⟩
  | cons B rest ih =>
    have ⟨hBne, hBanti⟩ := hord.1 B List.mem_cons_self
    have hrest_blocks : ∀ C ∈ rest, C ≠ [] ∧ C.Pairwise incomp :=
      fun C hC => hord.1 C (List.mem_cons_of_mem B hC)
    have ⟨hB_lt_rest, hrest_pw⟩ := List.pairwise_cons.mp hord.2
    cases hBeq : B with
    | nil => exact False.elim (hBne hBeq)
    | cons y ys =>
      have hyB : y ∈ B := by rw [hBeq]; exact List.mem_cons_self
      have hyF : y ∈ X :: (B :: rest).flatten := by
        simp only [List.mem_cons, List.mem_flatten]
        exact Or.inr ⟨B, Or.inl rfl, hyB⟩
      have hXF : X ∈ X :: (B :: rest).flatten := List.mem_cons_self
      have hB_inc_y : ∀ w ∈ B, w ≠ y → incomp y w := by
        intro w hw hwy
        rw [hBeq] at hBanti hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact False.elim (hwy rfl)
        · exact (List.pairwise_cons.mp hBanti).1 w hw'
      by_cases hXy : ∀ z, z ∈ X → z ∈ y
      · have hXpy : properSub X y := ⟨hXy, fun hyx => hdist B List.mem_cons_self y hyB ⟨hXy, hyx⟩⟩
        have hX_lt_B : ∀ w ∈ B, properSub X w := by
          intro w hw
          by_cases hwy : w = y
          · exact hwy ▸ hXpy
          · have hinc := hB_inc_y w hw hwy
            have hwF : w ∈ X :: (B :: rest).flatten := by
              simp only [List.mem_cons, List.mem_flatten]
              exact Or.inr ⟨B, Or.inl rfl, hw⟩
            have hXw_neq := hdist B List.mem_cons_self w hw
            by_cases h1 : ∀ z, z ∈ X → z ∈ w
            · exact ⟨h1, fun h2 => hXw_neq ⟨h1, h2⟩⟩
            · by_cases h2 : ∀ z, z ∈ w → z ∈ X
              · exact False.elim (hinc.2 (fun z hz => hXy z (h2 z hz)))
              · exact False.elim (hno X hXF y hyF w hwF hXpy ⟨h1, h2⟩ hinc)
        have hX_lt_rest : ∀ C ∈ rest, ∀ w ∈ C, properSub X w := by
          intro C hC w hw
          have hyw := hB_lt_rest C hC y hyB w hw
          refine ⟨fun z hz => hyw.1 z (hXpy.1 z hz), ?_⟩
          intro hwX
          exact hXpy.2 (fun z hz => hwX z (hyw.1 z hz))
        refine ⟨[X] :: B :: rest, ⟨?_, ?_⟩, by simp [hBeq]⟩
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hCr
          · exact ⟨by simp, by simp⟩
          · exact hord.1 C hCr
        · refine List.pairwise_cons.mpr ⟨?_, hord.2⟩
          intro C hC a ha b hb
          simp only [List.mem_singleton] at ha; subst ha
          rcases List.mem_cons.mp hC with rfl | hCr
          · exact hX_lt_B b hb
          · exact hX_lt_rest C hCr b hb
      · by_cases hyX : ∀ z, z ∈ y → z ∈ X
        · have hypx : properSub y X := ⟨hyX, hXy⟩
          have hB_lt_X : ∀ w ∈ B, properSub w X := by
            intro w hw
            by_cases hwy : w = y
            · exact hwy ▸ hypx
            · have hinc := hB_inc_y w hw hwy
              have hwF : w ∈ X :: (B :: rest).flatten := by
                simp only [List.mem_cons, List.mem_flatten]
                exact Or.inr ⟨B, Or.inl rfl, hw⟩
              have hXw_neq := hdist B List.mem_cons_self w hw
              by_cases h1 : ∀ z, z ∈ w → z ∈ X
              · exact ⟨h1, fun h2 => hXw_neq ⟨h2, h1⟩⟩
              · by_cases h2 : ∀ z, z ∈ X → z ∈ w
                · exact False.elim (hinc.1 (fun z hz => h2 z (hyX z hz)))
                · exact False.elim (hno y hyF X hXF w hwF hypx hinc ⟨h2, h1⟩)
          have hrest_ord : isOrderedBlocks rest := ⟨hrest_blocks, hrest_pw⟩
          have hdist_r : ∀ C ∈ rest, ∀ w ∈ C, ¬ eqSet X w :=
            fun C hC => hdist C (List.mem_cons_of_mem B hC)
          have hno_r : ∀ A ∈ X :: rest.flatten, ∀ B' ∈ X :: rest.flatten,
              ∀ C ∈ X :: rest.flatten, properSub A B' → incomp A C → incomp B' C → False := by
            intro A hA B' hB' C hC
            have lift : ∀ u ∈ X :: rest.flatten, u ∈ X :: (B :: rest).flatten := by
              intro u hu
              rcases List.mem_cons.mp hu with rfl | hur
              · exact List.mem_cons_self
              · simp only [List.mem_cons, List.mem_flatten] at hur ⊢
                rcases hur with ⟨D, hD, hDu⟩
                exact Or.inr ⟨D, Or.inr hD, hDu⟩
            exact hno A (lift A hA) B' (lift B' hB') C (lift C hC)
          rcases ih hrest_ord hdist_r hno_r with ⟨rest', hord', hperm'⟩
          refine ⟨B :: rest', ⟨?_, ?_⟩, ?_⟩
          · intro C hC
            rcases List.mem_cons.mp hC with rfl | hCr
            · exact ⟨hBne, hBanti⟩
            · exact hord'.1 C hCr
          · refine List.pairwise_cons.mpr ⟨?_, hord'.2⟩
            intro C hC a ha b hb
            have hb_mem : b ∈ X :: rest.flatten :=
              hperm'.mem_iff.mp (List.mem_flatten.mpr ⟨C, hC, hb⟩)
            rcases List.mem_cons.mp hb_mem with rfl | hbr
            · exact hB_lt_X a ha
            · rcases List.mem_flatten.mp hbr with ⟨D, hD, hbD⟩
              exact hB_lt_rest D hD a ha b hbD
          · simp only [List.flatten_cons]
            have hmid : (B ++ X :: rest.flatten).Perm (X :: (B ++ rest.flatten)) :=
              List.perm_middle
            have hres := (List.Perm.append_left B hperm').trans hmid
            simpa [hBeq] using hres
        · have hXy_inc : incomp X y := ⟨hXy, hyX⟩
          have hX_inc_B : ∀ w ∈ B, incomp X w := by
            intro w hw
            by_cases hwy : w = y
            · exact hwy ▸ hXy_inc
            · have hinc := hB_inc_y w hw hwy
              have hwF : w ∈ X :: (B :: rest).flatten := by
                simp only [List.mem_cons, List.mem_flatten]
                exact Or.inr ⟨B, Or.inl rfl, hw⟩
              exact incomp_trans_of_no_triple
                (fun A hA B' hB' C hC => by
                  have l : ∀ u ∈ [X, y, w], u ∈ X :: (B :: rest).flatten := by
                    intro u hu
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                    rcases hu with rfl | rfl | rfl
                    · exact hXF
                    · exact hyF
                    · exact hwF
                  exact hno A (l A hA) B' (l B' hB') C (l C hC))
                hXy_inc hinc (hdist B List.mem_cons_self w hw)
          have hX_lt_rest : ∀ C ∈ rest, ∀ w ∈ C, properSub X w := by
            intro C hC w hw
            have hyw := hB_lt_rest C hC y hyB w hw
            have hwF : w ∈ X :: (B :: rest).flatten := by
              simp only [List.mem_cons, List.mem_flatten]
              exact Or.inr ⟨C, Or.inr hC, hw⟩
            have hXw_neq := hdist C (List.mem_cons_of_mem B hC) w hw
            by_cases h1 : ∀ z, z ∈ X → z ∈ w
            · exact ⟨h1, fun h2 => hXw_neq ⟨h1, h2⟩⟩
            · by_cases h2 : ∀ z, z ∈ w → z ∈ X
              · exact False.elim (hyX (fun z hz => h2 z (hyw.1 z hz)))
              · exact False.elim (hno y hyF w hwF X hXF hyw ⟨hyX, hXy⟩ ⟨h2, h1⟩)
          refine ⟨(X :: B) :: rest, ⟨?_, ?_⟩, by simp [hBeq]⟩
          · intro C hC
            rcases List.mem_cons.mp hC with rfl | hCr
            · exact ⟨by simp, List.pairwise_cons.mpr ⟨hX_inc_B, hBanti⟩⟩
            · exact hrest_blocks C hCr
          · refine List.pairwise_cons.mpr ⟨?_, hrest_pw⟩
            intro C hC a ha b hb
            rcases List.mem_cons.mp ha with rfl | haB
            · exact hX_lt_rest C hC b hb
            · exact hB_lt_rest C hC a haB b hb

theorem decompose_legal (n : Nat) (F : List SetN) (hF : isLegal n F) :
    ∃ blocks : List (List SetN),
      isOrderedBlocks blocks ∧
      blocks.flatten.Perm F := by
  induction F with
  | nil => exact ⟨[], ⟨fun _ h => by simp at h, List.Pairwise.nil⟩, List.Perm.nil⟩
  | cons X rest ih =>
    have ⟨hvalid, hdist, hno⟩ := hF
    have ⟨hXd, hd_r⟩ := List.pairwise_cons.mp hdist
    have hrest_legal : isLegal n rest :=
      ⟨fun Y hY => hvalid Y (List.mem_cons_of_mem X hY), hd_r,
       fun A hA B hB C hC => hno A (List.mem_cons_of_mem X hA)
         B (List.mem_cons_of_mem X hB) C (List.mem_cons_of_mem X hC)⟩
    rcases ih hrest_legal with ⟨blocks, hord, hperm⟩
    have hdist_b : ∀ B ∈ blocks, ∀ Y ∈ B, ¬ eqSet X Y := fun B hB Y hY =>
      hXd Y (hperm.mem_iff.mp (List.mem_flatten.mpr ⟨B, hB, hY⟩))
    have hno_b : ∀ A ∈ X :: blocks.flatten, ∀ B ∈ X :: blocks.flatten,
        ∀ C ∈ X :: blocks.flatten, properSub A B → incomp A C → incomp B C → False := by
      intro A hA B hB C hC
      have l : ∀ u ∈ X :: blocks.flatten, u ∈ X :: rest := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hub
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem X (hperm.mem_iff.mp hub)
      exact hno A (l A hA) B (l B hB) C (l C hC)
    rcases insert_into_blocks X blocks hord hdist_b hno_b with ⟨blocks', hord', hperm'⟩
    exact ⟨blocks', hord', hperm'.trans (hperm.cons X)⟩

/-! ### Section 6: Block Union/Intersection, Interval LYM, and Block Bounds -/

private def dedupList : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.contains x then dedupList xs else x :: dedupList xs

private theorem dedupList_mem {l : List Nat} {x : Nat} : x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    split
    · rename_i hc
      simp only [List.contains_eq_mem, decide_eq_true_eq] at hc
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun he => he ▸ hc) id⟩
    · simp only [List.mem_cons, ih]

private theorem dedupList_nodup (l : List Nat) : (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    split
    · exact ih
    · rename_i hc
      simp only [List.contains_eq_mem] at hc
      exact List.nodup_cons.mpr ⟨fun h => hc (by simpa using dedupList_mem.mp h), ih⟩

def blockUnion (B : List SetN) : SetN := dedupList B.flatten

theorem blockUnion_nodup (B : List SetN) : (blockUnion B).Nodup :=
  dedupList_nodup _

theorem mem_blockUnion {B : List SetN} {x : Nat} :
    x ∈ blockUnion B ↔ ∃ X ∈ B, x ∈ X := by
  simp [blockUnion, dedupList_mem, List.mem_flatten]

theorem sub_blockUnion {B : List SetN} {X : SetN} (hX : X ∈ B) :
    ∀ y, y ∈ X → y ∈ blockUnion B :=
  fun _ hx => mem_blockUnion.mpr ⟨X, hX, hx⟩

def blockInter : List SetN → SetN
  | [] => []
  | [X] => X
  | X :: Y :: rest => (blockInter (Y :: rest)).filter (fun x => X.contains x)

theorem blockInter_nodup {B : List SetN} (hnd : ∀ X ∈ B, X.Nodup) :
    (blockInter B).Nodup := by
  induction B with
  | nil => simp [blockInter]
  | cons X rest ih =>
    cases rest with
    | nil => exact hnd X List.mem_cons_self
    | cons Y ys =>
      simp only [blockInter]
      exact (ih (fun Z hZ => hnd Z (List.mem_cons_of_mem X hZ))).filter _

theorem mem_blockInter {B : List SetN} (hne : B ≠ []) {x : Nat} :
    x ∈ blockInter B ↔ ∀ X ∈ B, x ∈ X := by
  induction B with
  | nil => exact False.elim (hne rfl)
  | cons X rest ih =>
    cases rest with
    | nil => simp [blockInter]
    | cons Y ys =>
      simp only [blockInter, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq,
        ih (by simp), List.mem_cons]
      constructor
      · rintro ⟨hrest, hX⟩ Z (rfl | hZ)
        · exact hX
        · exact hrest Z hZ
      · intro hall
        exact ⟨fun Z hZ => hall Z (Or.inr hZ), hall X (Or.inl rfl)⟩

theorem blockInter_sub {B : List SetN} (hne : B ≠ []) {X : SetN} (hX : X ∈ B) :
    ∀ x, x ∈ blockInter B → x ∈ X :=
  fun _ hx => (mem_blockInter hne).mp hx X hX

private theorem block_inter_lt_of_multiset {B : List SetN} (hBne : B ≠ [])
    (hanti : B.Pairwise incomp) (hnd : ∀ X ∈ B, X.Nodup) (hmult : 2 ≤ B.length) :
    ∀ X ∈ B, (blockInter B).length + 1 ≤ X.length ∧ X.length + 1 ≤ (blockUnion B).length := by
  cases B with
  | nil => simp at hBne
  | cons A rest =>
    cases rest with
    | nil => simp at hmult
    | cons C cs =>
      have hAC : incomp A C := (List.pairwise_cons.mp hanti).1 C List.mem_cons_self
      have hpair_inc : ∀ X ∈ (A :: C :: cs), ∃ Y ∈ (A :: C :: cs), incomp X Y := by
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hXr
        · exact ⟨C, List.mem_cons_of_mem _ List.mem_cons_self, hAC⟩
        · have hAX : incomp A X := (List.pairwise_cons.mp hanti).1 X hXr
          exact ⟨A, List.mem_cons_self, ⟨hAX.2, hAX.1⟩⟩
      intro X hX
      rcases hpair_inc X hX with ⟨Y, hY, hinc⟩
      constructor
      · have hsub : ∀ z, z ∈ blockInter (A :: C :: cs) → z ∈ X := blockInter_sub (by simp) hX
        have hnot : ¬ (∀ z, z ∈ X → z ∈ blockInter (A :: C :: cs)) :=
          fun h => hinc.1 (fun z hz => blockInter_sub (by simp) hY z (h z hz))
        exact length_lt_of_properSub (blockInter_nodup hnd) ⟨hsub, hnot⟩
      · have hsub : ∀ z, z ∈ X → z ∈ blockUnion (A :: C :: cs) := sub_blockUnion hX
        have hnot : ¬ (∀ z, z ∈ blockUnion (A :: C :: cs) → z ∈ X) :=
          fun h => hinc.2 (fun z hz => h z (sub_blockUnion hY z hz))
        exact length_lt_of_properSub (hnd X hX) ⟨hsub, hnot⟩

private theorem block_union_le_next_inter {B1 B2 : List SetN}
    (hB2ne : B2 ≠ [])
    (hlt : ∀ X ∈ B1, ∀ Y ∈ B2, properSub X Y) :
    (blockUnion B1).length ≤ (blockInter B2).length := by
  apply length_le_of_sub (blockUnion_nodup B1)
  intro x hx
  rcases mem_blockUnion.mp hx with ⟨X, hX, hxX⟩
  exact (mem_blockInter hB2ne).mpr fun Y hY => (hlt X hX Y hY).1 x hxX

/-- Interval LYM: for an antichain B of nodup sets with I subseteq X subseteq U,
    sum_{X in B} (|X| - |I|)! * (|U| - |X|)! <= (|U| - |I|)!. -/
theorem lym_interval {I U : SetN} {B : List SetN}
    (hI : I.Nodup) (hU : U.Nodup)
    (hIU : ∀ x, x ∈ I → x ∈ U)
    (hvalid : ∀ X ∈ B, X.Nodup ∧ (∀ x, x ∈ I → x ∈ X) ∧ (∀ x, x ∈ X → x ∈ U))
    (hanti : B.Pairwise incomp) :
    (B.map (fun X => fact (X.length - I.length) * fact (U.length - X.length))).sum ≤
    fact (U.length - I.length) := by
  let G := diffList U I
  let A := B.map (fun X => diffList X I)
  have hGnd : G.Nodup := diffList_nodup hU
  have hGlen : G.length = U.length - I.length := diffList_length hU hI hIU
  have hAvalid : ∀ Y ∈ A, Y.Nodup ∧ (∀ x, x ∈ Y → x ∈ G) := by
    intro Y hY
    rcases List.mem_map.mp hY with ⟨X, hX, rfl⟩
    refine ⟨diffList_nodup (hvalid X hX).1, ?_⟩
    intro x hx
    have ⟨hxX, hxI⟩ := diffList_mem_iff.mp hx
    exact diffList_mem_iff.mpr ⟨(hvalid X hX).2.2 x hxX, hxI⟩
  have hAanti : A.Pairwise incomp := by
    have haux : ∀ L : List SetN,
        (∀ X ∈ L, X.Nodup ∧ (∀ x, x ∈ I → x ∈ X) ∧ (∀ x, x ∈ X → x ∈ U)) →
        L.Pairwise incomp → (L.map (fun X => diffList X I)).Pairwise incomp := by
      intro L hLv hLa
      induction L with
      | nil => exact List.Pairwise.nil
      | cons X rest ih =>
        have ⟨hX, hrest⟩ := List.pairwise_cons.mp hLa
        have hXsub := (hLv X List.mem_cons_self).2.1
        refine List.pairwise_cons.mpr ⟨?_, ih (fun Z hZ => hLv Z (List.mem_cons_of_mem X hZ)) hrest⟩
        intro Y' hY'
        rcases List.mem_map.mp hY' with ⟨Z, hZ, rfl⟩
        have hZsub := (hLv Z (List.mem_cons_of_mem X hZ)).2.1
        have hinc := hX Z hZ
        constructor
        · intro hsub
          apply hinc.1
          intro x hx
          by_cases hxI : x ∈ I
          · exact hZsub x hxI
          · exact (diffList_mem_iff.mp (hsub x (diffList_mem_iff.mpr ⟨hx, hxI⟩))).1
        · intro hsub
          apply hinc.2
          intro x hx
          by_cases hxI : x ∈ I
          · exact hXsub x hxI
          · exact (diffList_mem_iff.mp (hsub x (diffList_mem_iff.mpr ⟨hx, hxI⟩))).1
    exact haux B hvalid hanti
  have hlym := lym_nat G A hGnd hAvalid hAanti
  rw [hGlen] at hlym
  have hmap_eq : A.map (fun Y => fact Y.length * fact (U.length - I.length - Y.length)) =
      B.map (fun X => fact (X.length - I.length) * fact (U.length - X.length)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro X hX
    have hv := hvalid X hX
    have hdl : (diffList X I).length = X.length - I.length := diffList_length hv.1 hI hv.2.1
    have hIleX : I.length ≤ X.length := length_le_of_sub hI hv.2.1
    have hXleU : X.length ≤ U.length := length_le_of_sub hv.1 hv.2.2
    simp only [Function.comp_apply, hdl]
    have hsub : U.length - I.length - (X.length - I.length) = U.length - X.length := by omega
    rw [hsub]
  rw [hmap_eq] at hlym
  exact hlym

/-- Boundary upper bound: if every X in antichain B satisfies X subseteq U (|U| = b <= n),
    then n * lubellSum n B <= b * fact n. -/
theorem boundary_block_bound {n : Nat} {U : SetN} {B : List SetN}
    (hU : U.Nodup) (hbn : U.length ≤ n)
    (hvalid : ∀ X ∈ B, X.Nodup ∧ 1 ≤ X.length ∧ (∀ x, x ∈ X → x ∈ U))
    (hanti : B.Pairwise incomp) :
    n * lubellSum n B ≤ U.length * fact n := by
  let b := U.length
  have hterm : ∀ X ∈ B,
      n * (fact X.length * fact (n - X.length)) * fact b ≤
      b * fact n * (fact X.length * fact (b - X.length)) := by
    intro X hX
    have ⟨hXnd, hXk1, hXU⟩ := hvalid X hX
    let k := X.length
    have hkb : k ≤ b := length_le_of_sub hXnd hXU
    have hbc := boundary_choose_le (n := n) (b := b) (k := k) hXk1 hkb hbn
    have hfb := choose_mul_fact b k hkb
    have hfn := choose_mul_fact n k (by omega)
    calc n * (fact k * fact (n - k)) * fact b
        = n * (fact k * fact (n - k)) * (choose b k * (fact k * fact (b - k))) := by rw [hfb]
      _ = (n * choose b k) * (fact k * fact (n - k)) * (fact k * fact (b - k)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (b * choose n k) * (fact k * fact (n - k)) * (fact k * fact (b - k)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbc)
      _ = b * (choose n k * (fact k * fact (n - k))) * (fact k * fact (b - k)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = b * fact n * (fact k * fact (b - k)) := by rw [hfn]
  have hsum : n * lubellSum n B * fact b ≤
      b * fact n * (B.map (fun X => fact X.length * fact (b - X.length))).sum := by
    rw [lubellSum, ← sum_scale_le, ← sum_scale_right, ← sum_scale_le]
    exact sum_le_sum_pointwise B _ _ hterm
  have hlym : (B.map (fun X => fact X.length * fact (b - X.length))).sum ≤ fact b := by
    have h := lym_interval (I := []) (U := U) (B := B) List.nodup_nil hU
      (fun _ h => by simp at h)
      (fun X hX => ⟨(hvalid X hX).1, fun _ h => by simp at h, (hvalid X hX).2.2⟩)
      hanti
    simpa [b] using h
  have htot : n * lubellSum n B * fact b ≤ b * fact n * fact b :=
    Nat.le_trans hsum (Nat.mul_le_mul_left _ hlym)
  exact Nat.le_of_mul_le_mul_right htot (fact_pos b)

/-- Dual boundary upper bound (complementation): if every X in antichain B satisfies
    I subseteq X subseteq [n] and |X| < n, then n * lubellSum n B <= (n - |I|) * fact n. -/
theorem upper_boundary_block_bound {n : Nat} {I : SetN} {B : List SetN}
    (hI : I.Nodup) (hIsub : ∀ x ∈ I, x < n)
    (hvalid : ∀ X ∈ B, isValidSet n X ∧ (∀ x, x ∈ I → x ∈ X))
    (hanti : B.Pairwise incomp) :
    n * lubellSum n B ≤ (n - I.length) * fact n := by
  let G := List.range n
  have hGnd : G.Nodup := List.nodup_range
  have hGlen : G.length = n := List.length_range
  let U' := diffList G I
  let B' := B.map (fun X => diffList G X)
  have hU'nd : U'.Nodup := diffList_nodup hGnd
  have hU'len : U'.length = n - I.length := by
    rw [diffList_length hGnd hI (fun x hx => List.mem_range.mpr (hIsub x hx)), hGlen]
  have hB'valid : ∀ Y ∈ B', Y.Nodup ∧ 1 ≤ Y.length ∧ (∀ x, x ∈ Y → x ∈ U') := by
    intro Y hY
    rcases List.mem_map.mp hY with ⟨X, hX, rfl⟩
    have ⟨hv, hIX⟩ := hvalid X hX
    have hXsub : ∀ x, x ∈ X → x ∈ G := fun x hx => List.mem_range.mpr (hv.2.1 x hx)
    have hdl : (diffList G X).length = n - X.length := by
      rw [diffList_length hGnd hv.1 hXsub, hGlen]
    refine ⟨diffList_nodup hGnd, by rw [hdl]; have := hv.2.2.2; omega, ?_⟩
    intro x hx
    have ⟨hxG, hxX⟩ := diffList_mem_iff.mp hx
    exact diffList_mem_iff.mpr ⟨hxG, fun hxI => hxX (hIX x hxI)⟩
  have hB'anti : B'.Pairwise incomp := by
    have haux : ∀ L : List SetN,
        (∀ X ∈ L, isValidSet n X ∧ (∀ x, x ∈ I → x ∈ X)) →
        L.Pairwise incomp → (L.map (fun X => diffList G X)).Pairwise incomp := by
      intro L hLv hLa
      induction L with
      | nil => exact List.Pairwise.nil
      | cons X rest ih =>
        have ⟨hX, hrest⟩ := List.pairwise_cons.mp hLa
        have hXsub : ∀ x, x ∈ X → x ∈ G :=
          fun x hx => List.mem_range.mpr ((hLv X List.mem_cons_self).1.2.1 x hx)
        refine List.pairwise_cons.mpr ⟨?_, ih (fun Z hZ => hLv Z (List.mem_cons_of_mem X hZ)) hrest⟩
        intro Y' hY'
        rcases List.mem_map.mp hY' with ⟨Z, hZ, rfl⟩
        have hZsub : ∀ x, x ∈ Z → x ∈ G :=
          fun x hx => List.mem_range.mpr ((hLv Z (List.mem_cons_of_mem X hZ)).1.2.1 x hx)
        have hinc := hX Z hZ
        constructor
        · intro hsub
          apply hinc.2
          intro x hxZ
          refine Classical.byContradiction fun hxX => ?_
          exact (diffList_mem_iff.mp (hsub x (diffList_mem_iff.mpr ⟨hZsub x hxZ, hxX⟩))).2 hxZ
        · intro hsub
          apply hinc.1
          intro x hxX
          refine Classical.byContradiction fun hxZ => ?_
          exact (diffList_mem_iff.mp (hsub x (diffList_mem_iff.mpr ⟨hXsub x hxX, hxZ⟩))).2 hxX
    exact haux B hvalid hanti
  have hbd := boundary_block_bound hU'nd (by rw [hU'len]; exact Nat.sub_le n I.length) hB'valid hB'anti
  rw [hU'len] at hbd
  have hsum_eq : lubellSum n B' = lubellSum n B := by
    simp only [lubellSum, B', List.map_map]
    congr 1
    apply List.map_congr_left
    intro X hX
    have hv := (hvalid X hX).1
    have hXsub : ∀ x, x ∈ X → x ∈ G := fun x hx => List.mem_range.mpr (hv.2.1 x hx)
    have hdl : (diffList G X).length = n - X.length := by
      rw [diffList_length hGnd hv.1 hXsub, hGlen]
    simp only [Function.comp_apply, hdl]
    have hle : X.length ≤ n := by have := hv.2.2.2; omega
    have : n - (n - X.length) = X.length := by omega
    rw [this, Nat.mul_comm]
  rw [hsum_eq] at hbd
  exact hbd

/-- Uncharged multi-set middle block bound: n * lubellSum n B <= (|U| - |I|) * fact n. -/
theorem middle_multiset_bound {n : Nat} {I U : SetN} {B : List SetN}
    (hI : I.Nodup) (hU : U.Nodup) (hIU : ∀ x, x ∈ I → x ∈ U)
    (ha : 1 ≤ I.length) (hb : U.length ≤ n - 1)
    (hs : 2 ≤ U.length - I.length)
    (hvalid : ∀ X ∈ B, X.Nodup ∧ (∀ x, x ∈ I → x ∈ X) ∧ (∀ x, x ∈ X → x ∈ U) ∧
      I.length + 1 ≤ X.length ∧ X.length + 1 ≤ U.length)
    (hanti : B.Pairwise incomp) :
    n * lubellSum n B ≤ (U.length - I.length) * fact n := by
  let a := I.length
  let s := U.length - I.length
  have hIUle : a ≤ U.length := length_le_of_sub hI hIU
  have hterm : ∀ X ∈ B,
      n * (fact X.length * fact (n - X.length)) * fact s ≤
      s * fact n * (fact (X.length - a) * fact (U.length - X.length)) := by
    intro X hX
    have hv := hvalid X hX
    let t := X.length - a
    have hXt : X.length = a + t := by have := hv.2.2.2.1; omega
    have hUt : U.length - X.length = s - t := by omega
    have hmid := middle_multiset_choose_le (n := n) (a := a) (s := s) (t := t)
      ha hs (by omega) (by omega) (by omega)
    have hfs := choose_mul_fact s t (by omega)
    have hfn := choose_mul_fact n (a + t) (by omega)
    rw [hUt, hXt]
    calc n * (fact (a + t) * fact (n - (a + t))) * fact s
        = n * (fact (a + t) * fact (n - (a + t))) * (choose s t * (fact t * fact (s - t))) := by
            rw [hfs]
      _ = (n * choose s t) * (fact (a + t) * fact (n - (a + t))) * (fact t * fact (s - t)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (s * choose n (a + t)) * (fact (a + t) * fact (n - (a + t))) * (fact t * fact (s - t)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmid)
      _ = s * (choose n (a + t) * (fact (a + t) * fact (n - (a + t)))) * (fact t * fact (s - t)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = s * fact n * (fact t * fact (s - t)) := by rw [hfn]
      _ ≤ s * fact n * (fact (a + t - a) * fact (s - t)) := by
            rw [Nat.add_sub_cancel_left]; exact Nat.le_refl _
  have hsum : n * lubellSum n B * fact s ≤
      s * fact n * (B.map (fun X => fact (X.length - a) * fact (U.length - X.length))).sum := by
    rw [lubellSum, ← sum_scale_le, ← sum_scale_right, ← sum_scale_le]
    exact sum_le_sum_pointwise B _ _ hterm
  have hlym := lym_interval hI hU hIU
    (fun X hX => ⟨(hvalid X hX).1, (hvalid X hX).2.1, (hvalid X hX).2.2.1⟩) hanti
  have htot : n * lubellSum n B * fact s ≤ s * fact n * fact s :=
    Nat.le_trans hsum (Nat.mul_le_mul_left _ hlym)
  exact Nat.le_of_mul_le_mul_right htot (fact_pos s)

/-- Charged multi-set middle block bound (Vandermonde + Lemma 3):
    choose n 2 * n * lubellSum n B + n * fact n <= (|U| - |I|) * choose n 2 * fact n. -/
theorem middle_multiset_charged_bound {n : Nat} {I U : SetN} {B : List SetN}
    (hI : I.Nodup) (hU : U.Nodup) (hIU : ∀ x, x ∈ I → x ∈ U)
    (ha : 2 ≤ I.length) (hb : U.length ≤ n - 2)
    (hs : 2 ≤ U.length - I.length)
    (hvalid : ∀ X ∈ B, X.Nodup ∧ (∀ x, x ∈ I → x ∈ X) ∧ (∀ x, x ∈ X → x ∈ U) ∧
      I.length + 1 ≤ X.length ∧ X.length + 1 ≤ U.length)
    (hanti : B.Pairwise incomp) :
    choose n 2 * n * lubellSum n B + n * fact n ≤
    (U.length - I.length) * choose n 2 * fact n := by
  let a := I.length
  let s := U.length - I.length
  let m := n - s
  have hm : 4 ≤ m := by omega
  have hsm : s + m = n := by omega
  have hIUle : a ≤ U.length := length_le_of_sub hI hIU
  have hterm : ∀ X ∈ B,
      choose m 2 * (fact X.length * fact (n - X.length)) * fact s ≤
      fact n * (fact (X.length - a) * fact (U.length - X.length)) := by
    intro X hX
    have hv := hvalid X hX
    let t := X.length - a
    have hXt : X.length = a + t := by have := hv.2.2.2.1; omega
    have hUt : U.length - X.length = s - t := by omega
    have hvd : choose s t * choose m 2 ≤ choose n (a + t) := by
      calc choose s t * choose m 2
          ≤ choose s t * choose m a := Nat.mul_le_mul_left _ (choose_ge_choose_two ha (by omega))
        _ ≤ choose (s + m) (t + a) := choose_mul_choose_le s m t a
        _ = choose n (a + t) := by rw [hsm, Nat.add_comm t a]
    have hfs := choose_mul_fact s t (by omega)
    have hfn := choose_mul_fact n (a + t) (by omega)
    rw [hUt, hXt]
    calc choose m 2 * (fact (a + t) * fact (n - (a + t))) * fact s
        = choose m 2 * (fact (a + t) * fact (n - (a + t))) *
            (choose s t * (fact t * fact (s - t))) := by rw [hfs]
      _ = (choose s t * choose m 2) * (fact (a + t) * fact (n - (a + t))) *
            (fact t * fact (s - t)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ choose n (a + t) * (fact (a + t) * fact (n - (a + t))) *
            (fact t * fact (s - t)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hvd)
      _ = fact n * (fact t * fact (s - t)) := by rw [hfn]
      _ ≤ fact n * (fact (a + t - a) * fact (s - t)) := by
            rw [Nat.add_sub_cancel_left]; exact Nat.le_refl _
  have hsum : choose m 2 * lubellSum n B * fact s ≤
      fact n * (B.map (fun X => fact (X.length - a) * fact (U.length - X.length))).sum := by
    rw [lubellSum, ← sum_scale_le, ← sum_scale_right, ← sum_scale_le]
    exact sum_le_sum_pointwise B _ _ hterm
  have hlym := lym_interval hI hU hIU
    (fun X hX => ⟨(hvalid X hX).1, (hvalid X hX).2.1, (hvalid X hX).2.2.1⟩) hanti
  have hcm2 : choose m 2 * lubellSum n B ≤ fact n :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans hsum (Nat.mul_le_mul_left _ hlym)) (fact_pos s)
  have hmain := charged_main_le (s := s) (m := m) hs hm
  rw [hsm] at hmain
  have hscaled : choose m 2 * (choose n 2 * n * lubellSum n B + n * fact n) ≤
      choose m 2 * (s * choose n 2 * fact n) := by
    calc choose m 2 * (choose n 2 * n * lubellSum n B + n * fact n)
        = choose n 2 * n * (choose m 2 * lubellSum n B) + n * choose m 2 * fact n := by
            simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ choose n 2 * n * fact n + n * choose m 2 * fact n :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hcm2) _
      _ = n * (choose n 2 + choose m 2) * fact n := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ s * choose m 2 * choose n 2 * fact n := Nat.mul_le_mul_right _ hmain
      _ = choose m 2 * (s * choose n 2 * fact n) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left hscaled (choose_pos (by omega))

/-! ### Section 7: Disjoint Charging Induction, Main Theorem, Attainment, and Corollary -/

private def headSingCredit (n : Nat) (seen : Bool) (mid : List (List SetN)) : Nat :=
  match seen, mid with
  | true, [_] :: _ => n * fact n
  | _, _ => 0

private theorem single_block_le {n : Nat} {X : SetN} (h1 : 2 ≤ X.length) (h2 : X.length ≤ n - 2) :
    choose n 2 * n * lubellSum n [X] ≤ n * fact n := by
  have hc := choose_ge_choose_two h1 h2
  have hfn := choose_mul_fact n X.length (by omega)
  simp only [lubellSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  calc choose n 2 * n * (fact X.length * fact (n - X.length))
      = n * (choose n 2 * (fact X.length * fact (n - X.length))) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ n * (choose n X.length * (fact X.length * fact (n - X.length))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = n * fact n := by rw [hfn]

private theorem middle_charge_induction (n : Nat) (hn : 4 ≤ n)
    (mid : List (List SetN)) (b_prev a_end : Nat) (seen : Bool)
    (hb1 : 1 ≤ b_prev)
    (hb2 : seen = true → 2 ≤ b_prev)
    (ha_end : a_end ≤ n - 1)
    (hord : isOrderedBlocks mid)
    (hvalid : ∀ B ∈ mid, ∀ X ∈ B, isValidSet n X)
    (hleft : ∀ B ∈ mid, b_prev ≤ (blockInter B).length)
    (hright : ∀ B ∈ mid, (blockUnion B).length ≤ a_end)
    (hsing : ∀ B ∈ mid, B.length = 1 → ∀ X ∈ B, 2 ≤ X.length ∧ X.length ≤ n - 2) :
    choose n 2 * n * lubellSum n mid.flatten ≤
      ((a_end - b_prev) * choose n 2 + (if seen then 0 else n)) * fact n +
      headSingCredit n seen mid := by
  induction mid generalizing b_prev seen with
  | nil =>
    simp [lubellSum, headSingCredit]
  | cons B rest ih =>
    have ⟨hBne, hBanti⟩ := hord.1 B List.mem_cons_self
    have hBnd : ∀ X ∈ B, X.Nodup := fun X hX => (hvalid B List.mem_cons_self X hX).1
    have hB_lt_rest : ∀ C ∈ rest, ∀ X ∈ B, ∀ Y ∈ C, properSub X Y :=
      (List.pairwise_cons.mp hord.2).1
    have hrest_ord : isOrderedBlocks rest :=
      ⟨fun C hC => hord.1 C (List.mem_cons_of_mem B hC), (List.pairwise_cons.mp hord.2).2⟩
    have hrest_valid : ∀ C ∈ rest, ∀ X ∈ C, isValidSet n X :=
      fun C hC => hvalid C (List.mem_cons_of_mem B hC)
    have hrest_right : ∀ C ∈ rest, (blockUnion C).length ≤ a_end :=
      fun C hC => hright C (List.mem_cons_of_mem B hC)
    have hrest_sing : ∀ C ∈ rest, C.length = 1 → ∀ X ∈ C, 2 ≤ X.length ∧ X.length ≤ n - 2 :=
      fun C hC => hsing C (List.mem_cons_of_mem B hC)
    have hI_le_U : (blockInter B).length ≤ (blockUnion B).length := by
      cases hBeq : B with
      | nil => exact False.elim (hBne hBeq)
      | cons X _ =>
        have hXB : X ∈ B := by rw [hBeq]; exact List.mem_cons_self
        have h1 := length_le_of_sub (blockInter_nodup hBnd) (blockInter_sub hBne hXB)
        have h2 := length_le_of_sub (hBnd X hXB) (sub_blockUnion hXB)
        rw [hBeq] at h1 h2
        exact Nat.le_trans h1 h2
    let a := (blockInter B).length
    let b := (blockUnion B).length
    have hpa : b_prev ≤ a := hleft B List.mem_cons_self
    have hba : b ≤ a_end := hright B List.mem_cons_self
    have hrest_left_b : ∀ C ∈ rest, b ≤ (blockInter C).length := by
      intro C hC
      have ⟨hCne, _⟩ := hrest_ord.1 C hC
      exact block_union_le_next_inter hCne (hB_lt_rest C hC)
    have hflat : (B :: rest).flatten = B ++ rest.flatten := rfl
    rw [hflat, lubellSum_append, Nat.mul_add]
    have hcn_ge_n : n ≤ choose n 2 := choose_ge_n (by decide) (by omega)
    cases hBeq : B with
    | nil => exact False.elim (hBne hBeq)
    | cons X Xs =>
      cases Xs with
      | nil =>
        -- B = [X] is a singleton middle block
        have hXB : X ∈ B := by rw [hBeq]; exact List.mem_cons_self
        have hXbd := hsing B List.mem_cons_self (by rw [hBeq]; rfl) X hXB
        have hIeq : a = X.length := by simp [a, hBeq, blockInter]
        have hUeq : b = X.length := by
          apply Nat.le_antisymm
          · apply length_le_of_sub (blockUnion_nodup B)
            intro z hz
            rcases mem_blockUnion.mp hz with ⟨Y, hY, hzY⟩
            rw [hBeq, List.mem_singleton] at hY; subst hY; exact hzY
          · exact length_le_of_sub (hBnd X hXB) (sub_blockUnion hXB)
        have hsingle : choose n 2 * n * lubellSum n B ≤ n * fact n := by
          rw [hBeq]; exact single_block_le hXbd.1 hXbd.2
        have hrest_step : choose n 2 * n * lubellSum n rest.flatten ≤
            (a_end - b) * choose n 2 * fact n := by
          cases rest with
          | nil => simp [lubellSum]
          | cons C cs =>
            have ⟨hCne, _⟩ := hrest_ord.1 C List.mem_cons_self
            have hCnd : ∀ Y ∈ C, Y.Nodup := fun Y hY => (hrest_valid C List.mem_cons_self Y hY).1
            cases hCeq : C with
            | nil => exact False.elim (hCne hCeq)
            | cons Y Ys =>
              cases Ys with
              | nil =>
                -- Next block C = [Y] is also a singleton: gap |Y| - |X| >= 1 pays for C!
                have hYC : Y ∈ C := by rw [hCeq]; exact List.mem_cons_self
                have hYbd := hrest_sing C List.mem_cons_self (by rw [hCeq]; rfl) Y hYC
                have hYlen : (blockInter C).length = Y.length := by simp [hCeq, blockInter]
                have hXY : properSub X Y := hB_lt_rest C List.mem_cons_self X hXB Y hYC
                have hgap : b + 1 ≤ Y.length := by
                  rw [hUeq]; exact length_lt_of_properSub (hBnd X hXB) hXY
                have hC_left : ∀ D ∈ (C :: cs), Y.length ≤ (blockInter D).length := by
                  intro D hD
                  rcases List.mem_cons.mp hD with rfl | hDs
                  · rw [hYlen]; exact Nat.le_refl _
                  · have hCD := (List.pairwise_cons.mp hrest_ord.2).1 D hDs
                    have ⟨hDne, _⟩ := hrest_ord.1 D (List.mem_cons_of_mem C hDs)
                    have hUClen : (blockUnion C).length ≤ (blockInter D).length :=
                      block_union_le_next_inter hDne hCD
                    have hYU := length_le_of_sub (hCnd Y hYC) (sub_blockUnion hYC)
                    omega
                have hih := ih Y.length true (by have := hYbd.1; omega) (fun _ => hYbd.1)
                  hrest_ord hrest_valid hC_left hrest_right hrest_sing
                have hcred : headSingCredit n true (C :: cs) = n * fact n := by
                  rw [hCeq]; rfl
                rw [hcred] at hih
                simp only [ite_true, Nat.add_zero] at hih
                have hgap_pay : n * fact n ≤ (Y.length - b) * choose n 2 * fact n := by
                  calc n * fact n
                      ≤ choose n 2 * fact n := Nat.mul_le_mul_right _ hcn_ge_n
                    _ = 1 * choose n 2 * fact n := by simp
                    _ ≤ (Y.length - b) * choose n 2 * fact n :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
                rw [← hCeq]
                calc choose n 2 * n * lubellSum n (C :: cs).flatten
                    ≤ (a_end - Y.length) * choose n 2 * fact n + n * fact n := hih
                  _ ≤ (a_end - Y.length) * choose n 2 * fact n +
                        (Y.length - b) * choose n 2 * fact n := Nat.add_le_add_left hgap_pay _
                  _ = (a_end - b) * choose n 2 * fact n := by
                        rw [← Nat.add_mul, ← Nat.add_mul]
                        have hYle_end : Y.length ≤ a_end := by
                          have := hrest_right C List.mem_cons_self
                          have hYU := length_le_of_sub (hCnd Y hYC) (sub_blockUnion hYC)
                          omega
                        have : (a_end - Y.length) + (Y.length - b) = a_end - b := by omega
                        rw [this]
              | cons Y2 Ys2 =>
                have hih := ih b true (by omega) (fun _ => by omega)
                  hrest_ord hrest_valid hrest_left_b hrest_right hrest_sing
                have hcred : headSingCredit n true (C :: cs) = 0 := by
                  rw [hCeq]; rfl
                rw [hcred] at hih
                rw [← hCeq]
                simpa using hih
        have hmono : (a_end - b) * choose n 2 * fact n ≤ (a_end - b_prev) * choose n 2 * fact n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        have hsingle' : choose n 2 * n * lubellSum n [X] ≤ n * fact n := by
          rw [← hBeq]; exact hsingle
        cases seen with
        | false =>
          have hcred : headSingCredit n false ([X] :: rest) = 0 := rfl
          rw [hcred]
          simp only [Bool.false_eq_true, ite_false, Nat.add_mul, Nat.add_zero]
          calc choose n 2 * n * lubellSum n [X] + choose n 2 * n * lubellSum n rest.flatten
              ≤ n * fact n + (a_end - b) * choose n 2 * fact n := Nat.add_le_add hsingle' hrest_step
            _ ≤ n * fact n + (a_end - b_prev) * choose n 2 * fact n := Nat.add_le_add_left hmono _
            _ = (a_end - b_prev) * choose n 2 * fact n + n * fact n := Nat.add_comm _ _
        | true =>
          have hcred : headSingCredit n true ([X] :: rest) = n * fact n := rfl
          rw [hcred]
          simp only [ite_true, Nat.add_zero]
          calc choose n 2 * n * lubellSum n [X] + choose n 2 * n * lubellSum n rest.flatten
              ≤ n * fact n + (a_end - b) * choose n 2 * fact n := Nat.add_le_add hsingle' hrest_step
            _ ≤ n * fact n + (a_end - b_prev) * choose n 2 * fact n := Nat.add_le_add_left hmono _
            _ = (a_end - b_prev) * choose n 2 * fact n + n * fact n := Nat.add_comm _ _
      | cons X2 Xs2 =>
        -- B has >= 2 elements (multi-set middle block!)
        have hBmult : 2 ≤ B.length := by rw [hBeq]; simp
        have hBbounds := block_inter_lt_of_multiset hBne hBanti hBnd hBmult
        have hs2 : 2 ≤ b - a := by
          have hXB : X ∈ B := by rw [hBeq]; exact List.mem_cons_self
          have := hBbounds X hXB
          omega
        have hcred0 : headSingCredit n seen ((X :: X2 :: Xs2) :: rest) = 0 := by
          cases seen <;> rfl
        rw [hcred0, Nat.add_zero, ← hBeq]
        have hsplit_ba : (b - a) + (a_end - b) ≤ a_end - b_prev := by omega
        by_cases hcharge : seen = true ∧ headSingCredit n true rest = n * fact n
        · -- Charged by a following middle singleton (requires b <= n - 2 and a >= 2)!
          have hseen_t := hcharge.1
          subst hseen_t
          have ha2 : 2 ≤ a := Nat.le_trans (hb2 rfl) hpa
          have hpos_nf : 0 < n * fact n := Nat.mul_pos (by omega) (fact_pos n)
          have hb_le : b ≤ n - 2 := by
            cases rest with
            | nil => simp [headSingCredit] at hcharge; omega
            | cons C cs =>
              cases hCeq : C with
              | nil => simp [hCeq, headSingCredit] at hcharge; omega
              | cons Y Ys =>
                cases Ys with
                | nil =>
                  have hYC : Y ∈ C := by rw [hCeq]; exact List.mem_cons_self
                  have hYbd := hrest_sing C List.mem_cons_self (by rw [hCeq]; rfl) Y hYC
                  have hble := hrest_left_b C List.mem_cons_self
                  have hYlen : (blockInter C).length = Y.length := by simp [hCeq, blockInter]
                  omega
                | cons _ _ => simp [hCeq, headSingCredit] at hcharge; omega
          have hIU : ∀ x, x ∈ blockInter B → x ∈ blockUnion B := by
            intro x hx
            have hXB : X ∈ B := by rw [hBeq]; exact List.mem_cons_self
            exact sub_blockUnion hXB x (blockInter_sub hBne hXB x hx)
          have hBch : choose n 2 * n * lubellSum n B + n * fact n ≤
              (b - a) * choose n 2 * fact n :=
            middle_multiset_charged_bound (n := n) (I := blockInter B) (U := blockUnion B)
              (blockInter_nodup hBnd) (blockUnion_nodup B) hIU ha2 hb_le hs2
              (fun Z hZ => ⟨hBnd Z hZ, blockInter_sub hBne hZ, sub_blockUnion hZ, hBbounds Z hZ⟩)
              hBanti
          have hih := ih b true (by omega) (fun _ => by omega)
            hrest_ord hrest_valid hrest_left_b hrest_right hrest_sing
          rw [hcharge.2] at hih
          simp only [ite_true, Nat.add_zero] at hih ⊢
          have hadd := Nat.add_le_add hBch hih
          have hcancel : choose n 2 * n * lubellSum n B + choose n 2 * n * lubellSum n rest.flatten +
              n * fact n ≤ ((b - a) + (a_end - b)) * choose n 2 * fact n + n * fact n := by
            rw [Nat.add_mul, Nat.add_mul]
            omega
          have hres := Nat.le_of_add_le_add_right hcancel
          exact Nat.le_trans hres (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsplit_ba))
        · -- Uncharged multi-set middle block
          have hcred_r : headSingCredit n seen rest = 0 := by
            cases seen with
            | false => rfl
            | true =>
              cases rest with
              | nil => rfl
              | cons C cs =>
                cases C with
                | nil => rfl
                | cons Y Ys =>
                  cases Ys with
                  | nil => exact False.elim (hcharge ⟨rfl, rfl⟩)
                  | cons _ _ => rfl
          have hIU : ∀ x, x ∈ blockInter B → x ∈ blockUnion B := by
            intro x hx
            have hXB : X ∈ B := by rw [hBeq]; exact List.mem_cons_self
            exact sub_blockUnion hXB x (blockInter_sub hBne hXB x hx)
          have hBm := middle_multiset_bound (n := n) (I := blockInter B) (U := blockUnion B)
            (blockInter_nodup hBnd) (blockUnion_nodup B) hIU (by omega) (by omega) hs2
            (fun Z hZ => ⟨hBnd Z hZ, blockInter_sub hBne hZ, sub_blockUnion hZ, hBbounds Z hZ⟩)
            hBanti
          have hBm' : choose n 2 * n * lubellSum n B ≤ (b - a) * choose n 2 * fact n := by
            calc choose n 2 * n * lubellSum n B
                = choose n 2 * (n * lubellSum n B) := Nat.mul_assoc _ _ _
              _ ≤ choose n 2 * ((b - a) * fact n) := Nat.mul_le_mul_left _ hBm
              _ = (b - a) * choose n 2 * fact n := by
                    simp only [Nat.mul_assoc, Nat.mul_left_comm]
          have hih := ih b seen (by omega) (fun hs => by have := hb2 hs; omega)
            hrest_ord hrest_valid hrest_left_b hrest_right hrest_sing
          rw [hcred_r, Nat.add_zero] at hih
          have hadd := Nat.add_le_add hBm' hih
          simp only [Nat.add_mul] at hadd ⊢
          have hmono : (b - a) * choose n 2 * fact n + (a_end - b) * choose n 2 * fact n ≤
              (a_end - b_prev) * choose n 2 * fact n := by
            rw [← Nat.add_mul, ← Nat.add_mul]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsplit_ba)
          omega

/-- Helper: split a list of length >= 2 into head, middle, and last. -/
private theorem list_split_last {α : Type} : ∀ (l : List α), l ≠ [] →
    ∃ mid last, l = mid ++ [last]
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: ys, _ => by
    rcases list_split_last (y :: ys) (by simp) with ⟨mid, last, heq⟩
    exact ⟨x :: mid, last, by simp [heq]⟩

/-- Main Theorem (Strong Conjecture of arXiv:2612.37543v1 / FC #12705):
    For every n >= 4 and every legal family F subseteq 2^{[n]} \ {empty, [n]},
      lambda_n(F) <= 1 + 1 / C(n, 2),
    expressed in exact cleared-denominator Nat form:
      choose n 2 * lubellSum n F <= (choose n 2 + 1) * fact n. -/
theorem strong_lubell_upper (n : Nat) (hn : 4 ≤ n) (F : List SetN) (hF : isLegal n F) :
    choose n 2 * lubellSum n F ≤ (choose n 2 + 1) * fact n := by
  rcases decompose_legal n F hF with ⟨blocks, hord, hperm⟩
  have hvalid_b : ∀ B ∈ blocks, ∀ X ∈ B, isValidSet n X := by
    intro B hB X hX
    exact hF.1 X (hperm.mem_iff.mp (List.mem_flatten.mpr ⟨B, hB, hX⟩))
  rw [← lubellSum_perm hperm]
  cases blocks with
  | nil => simp [lubellSum]
  | cons B1 rest =>
    cases rest with
    | nil =>
      -- Single antichain: standard LYM gives lambda_n(B1) <= 1 <= 1 + 1/C(n, 2)
      have ⟨_, hB1anti⟩ := hord.1 B1 List.mem_cons_self
      have hlym := lym_nat (List.range n) B1 List.nodup_range
        (fun X hX => let hv := hvalid_b B1 List.mem_cons_self X hX
          ⟨hv.1, fun x hx => List.mem_range.mpr (hv.2.1 x hx)⟩) hB1anti
      rw [List.length_range] at hlym
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      calc choose n 2 * lubellSum n B1
          ≤ choose n 2 * fact n := Nat.mul_le_mul_left _ hlym
        _ ≤ (choose n 2 + 1) * fact n := Nat.mul_le_mul_right _ (by omega)
    | cons B2 rest2 =>
      rcases list_split_last (B2 :: rest2) (by simp) with ⟨mid, Br, hsplit⟩
      have hblocks_eq : B1 :: B2 :: rest2 = B1 :: (mid ++ [Br]) := by rw [hsplit]
      have hflat : (B1 :: B2 :: rest2).flatten = B1 ++ mid.flatten ++ Br := by
        rw [hblocks_eq]; simp [List.flatten_append, List.append_assoc]
      have hmem_B1 : B1 ∈ B1 :: (mid ++ [Br]) := List.mem_cons_self
      have hmem_Br : Br ∈ B1 :: (mid ++ [Br]) := by
        simp [List.mem_cons, List.mem_append]
      have hmem_mid : ∀ B ∈ mid, B ∈ B1 :: (mid ++ [Br]) :=
        fun B hB => List.mem_cons_of_mem B1 (List.mem_append_left [Br] hB)
      rw [hblocks_eq] at hord hvalid_b
      have ⟨hB1ne, hB1anti⟩ := hord.1 B1 hmem_B1
      have ⟨hBrne, hBranti⟩ := hord.1 Br hmem_Br
      have hB1nd : ∀ X ∈ B1, X.Nodup := fun X hX => (hvalid_b B1 hmem_B1 X hX).1
      have hBrnd : ∀ X ∈ Br, X.Nodup := fun X hX => (hvalid_b Br hmem_Br X hX).1
      -- Boundary bounds on B1 and Br
      have hb1_le_n : (blockUnion B1).length ≤ n := by
        have := length_le_of_sub (blockUnion_nodup B1)
          (fun x hx => by
            rcases mem_blockUnion.mp hx with ⟨X, hX, hxX⟩
            exact List.mem_range.mpr ((hvalid_b B1 hmem_B1 X hX).2.1 x hxX))
        simpa [List.length_range] using this
      have hb1_ge_1 : 1 ≤ (blockUnion B1).length := by
        cases hB1eq : B1 with
        | nil => exact False.elim (hB1ne hB1eq)
        | cons X0 _ =>
          have hX0 : X0 ∈ B1 := by rw [hB1eq]; exact List.mem_cons_self
          have hv := hvalid_b B1 hmem_B1 X0 hX0
          have hle := length_le_of_sub hv.1 (sub_blockUnion hX0)
          rw [hB1eq] at hle
          exact Nat.le_trans hv.2.2.1 hle
      have har_le_n1 : (blockInter Br).length ≤ n - 1 := by
        cases hBreq : Br with
        | nil => exact False.elim (hBrne hBreq)
        | cons Zr _ =>
          have hZr : Zr ∈ Br := by rw [hBreq]; exact List.mem_cons_self
          have hv := hvalid_b Br hmem_Br Zr hZr
          have hle := length_le_of_sub (blockInter_nodup hBrnd) (blockInter_sub hBrne hZr)
          have hZlt := hv.2.2.2
          have hZr_le : Zr.length ≤ n - 1 := by omega
          rw [hBreq] at hle
          exact Nat.le_trans hle hZr_le
      have hB1_lt_rest := (List.pairwise_cons.mp hord.2).1
      have hmid_Br_pw := (List.pairwise_cons.mp hord.2).2
      have hb1_le_ar : (blockUnion B1).length ≤ (blockInter Br).length :=
        block_union_le_next_inter hBrne
          (hB1_lt_rest Br (List.mem_append_right mid List.mem_cons_self))
      have hB1_bd : n * lubellSum n B1 ≤ (blockUnion B1).length * fact n :=
        boundary_block_bound (blockUnion_nodup B1) hb1_le_n
          (fun X hX => let hv := hvalid_b B1 hmem_B1 X hX
            ⟨hv.1, hv.2.2.1, sub_blockUnion hX⟩) hB1anti
      have hBr_bd : n * lubellSum n Br ≤ (n - (blockInter Br).length) * fact n :=
        upper_boundary_block_bound (blockInter_nodup hBrnd)
          (fun x hx => by
            cases hBreq : Br with
            | nil => exact False.elim (hBrne hBreq)
            | cons Zr _ =>
              have hZr : Zr ∈ Br := by rw [hBreq]; exact List.mem_cons_self
              exact (hvalid_b Br hmem_Br Zr hZr).2.1 x (blockInter_sub hBrne hZr x hx))
          (fun X hX => ⟨hvalid_b Br hmem_Br X hX, blockInter_sub hBrne hX⟩) hBranti
      -- Orderedness and bounds for mid
      have hmid_ord : isOrderedBlocks mid := by
        refine ⟨fun B hB => hord.1 B (hmem_mid B hB), ?_⟩
        exact (List.pairwise_append.mp hmid_Br_pw).1
      have hmid_lt_Br : ∀ B ∈ mid, ∀ X ∈ B, ∀ Y ∈ Br, properSub X Y :=
        fun B hB => (List.pairwise_append.mp hmid_Br_pw).2.2 B hB Br List.mem_cons_self
      have hmid_left : ∀ B ∈ mid, (blockUnion B1).length ≤ (blockInter B).length := by
        intro B hB
        have ⟨hBne, _⟩ := hmid_ord.1 B hB
        exact block_union_le_next_inter hBne (hB1_lt_rest B (List.mem_append_left [Br] hB))
      have hmid_right : ∀ B ∈ mid, (blockUnion B).length ≤ (blockInter Br).length := by
        intro B hB
        exact block_union_le_next_inter hBrne (hmid_lt_Br B hB)
      have hmid_sing : ∀ B ∈ mid, B.length = 1 → ∀ X ∈ B, 2 ≤ X.length ∧ X.length ≤ n - 2 := by
        intro B hB _ X hX
        cases hB1eq : B1 with
        | nil => exact False.elim (hB1ne hB1eq)
        | cons X0 _ =>
          cases hBreq : Br with
          | nil => exact False.elim (hBrne hBreq)
          | cons Zr _ =>
            have hX0 : X0 ∈ B1 := by rw [hB1eq]; exact List.mem_cons_self
            have hZr : Zr ∈ Br := by rw [hBreq]; exact List.mem_cons_self
            have hv0 := hvalid_b B1 hmem_B1 X0 hX0
            have hvX := hvalid_b B (hmem_mid B hB) X hX
            have hvr := hvalid_b Br hmem_Br Zr hZr
            have hlt1 := length_lt_of_properSub hv0.1
              (hB1_lt_rest B (List.mem_append_left [Br] hB) X0 hX0 X hX)
            have hlt2 := length_lt_of_properSub hvX.1 (hmid_lt_Br B hB X hX Zr hZr)
            have h0 := hv0.2.2.1
            have hr := hvr.2.2.2
            omega
      have hmid_bd := middle_charge_induction n hn mid
        (blockUnion B1).length (blockInter Br).length false
        hb1_ge_1 (fun h => by simp at h) har_le_n1 hmid_ord
        (fun B hB => hvalid_b B (hmem_mid B hB)) hmid_left hmid_right hmid_sing
      simp only [Bool.false_eq_true, ite_false, headSingCredit, Nat.add_zero] at hmid_bd
      have hB1_sc : choose n 2 * n * lubellSum n B1 ≤
          (blockUnion B1).length * choose n 2 * fact n := by
        calc choose n 2 * n * lubellSum n B1
            = choose n 2 * (n * lubellSum n B1) := Nat.mul_assoc _ _ _
          _ ≤ choose n 2 * ((blockUnion B1).length * fact n) := Nat.mul_le_mul_left _ hB1_bd
          _ = (blockUnion B1).length * choose n 2 * fact n := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
      have hBr_sc : choose n 2 * n * lubellSum n Br ≤
          (n - (blockInter Br).length) * choose n 2 * fact n := by
        calc choose n 2 * n * lubellSum n Br
            = choose n 2 * (n * lubellSum n Br) := Nat.mul_assoc _ _ _
          _ ≤ choose n 2 * ((n - (blockInter Br).length) * fact n) := Nat.mul_le_mul_left _ hBr_bd
          _ = (n - (blockInter Br).length) * choose n 2 * fact n := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
      have htotal_n : n * (choose n 2 * lubellSum n (B1 ++ mid.flatten ++ Br)) ≤
          n * ((choose n 2 + 1) * fact n) := by
        rw [lubellSum_append, lubellSum_append]
        have hsum_coeff :
            (blockUnion B1).length * choose n 2 +
            ((blockInter Br).length - (blockUnion B1).length) * choose n 2 +
            (n - (blockInter Br).length) * choose n 2 + n =
            n * (choose n 2 + 1) := by
          rw [← Nat.add_mul, ← Nat.add_mul]
          have h1 : (blockUnion B1).length + ((blockInter Br).length - (blockUnion B1).length) +
              (n - (blockInter Br).length) = n := by omega
          rw [h1, Nat.mul_add, Nat.mul_one]
        calc n * (choose n 2 * (lubellSum n B1 + lubellSum n mid.flatten + lubellSum n Br))
            = choose n 2 * n * lubellSum n B1 + choose n 2 * n * lubellSum n mid.flatten +
                choose n 2 * n * lubellSum n Br := by
                  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
          _ ≤ (blockUnion B1).length * choose n 2 * fact n +
                (((blockInter Br).length - (blockUnion B1).length) * choose n 2 + n) * fact n +
                (n - (blockInter Br).length) * choose n 2 * fact n :=
                  Nat.add_le_add (Nat.add_le_add hB1_sc hmid_bd) hBr_sc
          _ = ((blockUnion B1).length * choose n 2 +
                ((blockInter Br).length - (blockUnion B1).length) * choose n 2 +
                (n - (blockInter Br).length) * choose n 2 + n) * fact n := by
                  simp only [Nat.add_mul]; omega
          _ = n * (choose n 2 + 1) * fact n := by rw [hsum_coeff]
          _ = n * ((choose n 2 + 1) * fact n) := Nat.mul_assoc _ _ _
      rw [hflat]
      exact Nat.le_of_mul_le_mul_left htotal_n (by omega)

/-! ### Section 8: Exact Extremal Attainment & Weak Conjecture Corollary -/

private def rangeFrom : Nat → Nat → List Nat
  | _, 0 => []
  | start, count + 1 => start :: rangeFrom (start + 1) count

private theorem mem_rangeFrom {start count x : Nat} :
    x ∈ rangeFrom start count ↔ start ≤ x ∧ x < start + count := by
  induction count generalizing start with
  | zero => simp [rangeFrom]
  | succ c ih =>
    simp only [rangeFrom, List.mem_cons, ih]
    omega

private theorem nodup_rangeFrom (start count : Nat) : (rangeFrom start count).Nodup := by
  induction count generalizing start with
  | zero => simp [rangeFrom]
  | succ c ih =>
    simp only [rangeFrom]
    exact List.nodup_cons.mpr ⟨fun h => by have := mem_rangeFrom.mp h; omega, ih (start + 1)⟩

private theorem length_rangeFrom (start count : Nat) : (rangeFrom start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ c ih => simp [rangeFrom, ih]

/-- Extremal legal family F_n^* = {{0}, {1}, {0, 1}} union {[n] \ {j} : 2 <= j < n}. -/
def extremalFamily (n : Nat) : List SetN :=
  [[0], [1], [0, 1]] ++ (rangeFrom 2 (n - 2)).map (fun j => (List.range n).erase j)

private theorem mem_erase_range {n j x : Nat} :
    x ∈ (List.range n).erase j ↔ x < n ∧ x ≠ j := by
  rw [List.Nodup.mem_erase_iff List.nodup_range, List.mem_range]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

private theorem length_erase_range {n j : Nat} (hj : j < n) :
    ((List.range n).erase j).length = n - 1 := by
  rw [List.length_erase_of_mem (List.mem_range.mpr hj), List.length_range]

theorem extremal_isLegal (n : Nat) (hn : 4 ≤ n) : isLegal n (extremalFamily n) := by
  have hmem_head : ∀ X ∈ [[0], [1], [0, 1]],
      isValidSet n X := by
    intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨by simp, by simp; omega, by simp, by simp; omega⟩
    · exact ⟨by simp, by simp; omega, by simp, by simp; omega⟩
    · exact ⟨by simp, by simp; omega, by simp, by simp; omega⟩
  have hmem_coat : ∀ j ∈ rangeFrom 2 (n - 2), isValidSet n ((List.range n).erase j) := by
    intro j hj
    have ⟨hj2, hjn⟩ := mem_rangeFrom.mp hj
    have hjl : j < n := by omega
    refine ⟨List.nodup_range.erase j, fun x hx => (mem_erase_range.mp hx).1, ?_, ?_⟩
    · rw [length_erase_range hjl]; omega
    · rw [length_erase_range hjl]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    rcases List.mem_append.mp hX with h | h
    · exact hmem_head X h
    · rcases List.mem_map.mp h with ⟨j, hj, rfl⟩
      exact hmem_coat j hj
  · -- Distinctness
    have hcoat_pw : ((rangeFrom 2 (n - 2)).map (fun j => (List.range n).erase j)).Pairwise
        (fun a b => ¬ eqSet a b) := by
      have haux : ∀ L : List Nat, L.Nodup → (∀ j ∈ L, j < n) →
          (L.map (fun j => (List.range n).erase j)).Pairwise (fun a b => ¬ eqSet a b) := by
        intro L hnd hlt
        induction L with
        | nil => exact List.Pairwise.nil
        | cons j js ih =>
          have ⟨hj_not, hjs_nd⟩ := List.nodup_cons.mp hnd
          have hjn := hlt j List.mem_cons_self
          simp only [List.map_cons]
          refine List.pairwise_cons.mpr ⟨?_, ih hjs_nd (fun k hk => hlt k (List.mem_cons_of_mem j hk))⟩
          intro b hb heq
          rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
          have hne : j ≠ k := fun h => hj_not (h ▸ hk)
          have hmem : j ∈ (List.range n).erase k := mem_erase_range.mpr ⟨hjn, hne⟩
          exact (mem_erase_range.mp (heq.2 j hmem)).2 rfl
      exact haux (rangeFrom 2 (n - 2)) (nodup_rangeFrom 2 (n - 2))
        (fun j hj => by have := mem_rangeFrom.mp hj; omega)
    have hhead_pw : ([[0], [1], [0, 1]] : List SetN).Pairwise (fun a b => ¬ eqSet a b) := by
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩⟩⟩
      · intro b hb heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · have : 0 ∈ [1] := heq.1 0 (by simp); simp at this
        · have : 1 ∈ [0] := heq.2 1 (by simp); simp at this
      · intro b hb heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl
        have : 0 ∈ [1] := heq.2 0 (by simp); simp at this
    refine List.pairwise_append.mpr ⟨hhead_pw, hcoat_pw, ?_⟩
    intro a ha b hb heq
    rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
    have ⟨_, hjn⟩ := mem_rangeFrom.mp hj
    have hlen_a : a.length ≤ 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp
    have hlen_b := length_le_of_sub (List.nodup_range.erase j) heq.2
    rw [length_erase_range (by omega)] at hlen_b
    omega
  · -- Triple-freeness: every element of {{0},{1},{0,1}} is a proper subset of every coatom!
    have hhead_sub_coat : ∀ X ∈ [[0], [1], [0, 1]], ∀ j, 2 ≤ j → j < n →
        properSub X ((List.range n).erase j) := by
      intro X hX j hj2 hjn
      have hsub : ∀ x, x ∈ X → x ∈ (List.range n).erase j := by
        intro x hx
        rw [mem_erase_range]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl | rfl <;> simp at hx <;> omega
      have hlenX : X.length ≤ 2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl | rfl <;> simp
      have hndX : X.Nodup := (hmem_head X hX).1
      exact ⟨hsub, fun hrev => by
        have := length_le_of_sub (List.nodup_range.erase j) hrev
        rw [length_erase_range hjn] at this; omega⟩
    have hcoat_incomp : ∀ j k, 2 ≤ j → j < n → 2 ≤ k → k < n → j ≠ k →
        incomp ((List.range n).erase j) ((List.range n).erase k) := by
      intro j k hj2 hjn hk2 hkn hne
      constructor
      · intro h
        have := mem_erase_range.mp (h k (mem_erase_range.mpr ⟨hkn, hne.symm⟩))
        exact this.2 rfl
      · intro h
        have := mem_erase_range.mp (h j (mem_erase_range.mpr ⟨hjn, hne⟩))
        exact this.2 rfl
    intro A hA B hB C hC hp hAC hBC
    rcases List.mem_append.mp hA with hAh | hAc <;> rcases List.mem_append.mp hB with hBh | hBc <;>
      rcases List.mem_append.mp hC with hCh | hCc
    · -- A, B, C all in {[0], [1], [0,1]}: only {0} ⊂ {0,1} or {1} ⊂ {0,1}, wait C is {1} or {0} which is ⊂ {0,1}!
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hAh hBh hCh
      rcases hAh with rfl | rfl | rfl <;> rcases hBh with rfl | rfl | rfl <;>
        rcases hCh with rfl | rfl | rfl <;>
        simp [properSub, incomp] at hp hAC hBC
    · rcases List.mem_map.mp hCc with ⟨j, hj, rfl⟩
      have ⟨hj2, hjn⟩ := mem_rangeFrom.mp hj
      exact hAC.1 (hhead_sub_coat A hAh j hj2 (by omega)).1
    · rcases List.mem_map.mp hBc with ⟨j, hj, rfl⟩
      have ⟨hj2, hjn⟩ := mem_rangeFrom.mp hj
      exact hBC.2 (hhead_sub_coat C hCh j hj2 (by omega)).1
    · rcases List.mem_map.mp hBc with ⟨j, hj, rfl⟩
      rcases List.mem_map.mp hCc with ⟨k, hk, rfl⟩
      have ⟨hj2, hjn⟩ := mem_rangeFrom.mp hj
      have ⟨hk2, hkn⟩ := mem_rangeFrom.mp hk
      exact hAC.1 (hhead_sub_coat A hAh k hk2 (by omega)).1
    · rcases List.mem_map.mp hAc with ⟨j, hj, rfl⟩
      have ⟨hj2, hjn⟩ := mem_rangeFrom.mp hj
      exact (hhead_sub_coat B hBh j hj2 (by omega)).2 hp.1
    · rcases List.mem_map.mp hAc with ⟨j, hj, rfl⟩
      rcases List.mem_map.mp hCc with ⟨k, hk, rfl⟩
      have ⟨hj2, hjn⟩ := mem_rangeFrom.mp hj
      have ⟨hk2, hkn⟩ := mem_rangeFrom.mp hk
      exact (hhead_sub_coat B hBh j hj2 (by omega)).2 hp.1
    · rcases List.mem_map.mp hAc with ⟨j, hj, rfl⟩
      rcases List.mem_map.mp hBc with ⟨k, hk, rfl⟩
      have ⟨hj2, hjn⟩ := mem_rangeFrom.mp hj
      have ⟨hk2, hkn⟩ := mem_rangeFrom.mp hk
      by_cases hjk : j = k
      · subst hjk; exact hp.2 hp.1
      · exact (hcoat_incomp j k hj2 (by omega) hk2 (by omega) hjk).1 hp.1
    · rcases List.mem_map.mp hAc with ⟨j, hj, rfl⟩
      rcases List.mem_map.mp hBc with ⟨k, hk, rfl⟩
      have ⟨hj2, hjn⟩ := mem_rangeFrom.mp hj
      have ⟨hk2, hkn⟩ := mem_rangeFrom.mp hk
      by_cases hjk : j = k
      · subst hjk; exact hp.2 hp.1
      · exact (hcoat_incomp j k hj2 (by omega) hk2 (by omega) hjk).1 hp.1

theorem extremal_lubell (n : Nat) (hn : 4 ≤ n) :
    choose n 2 * lubellSum n (extremalFamily n) = (choose n 2 + 1) * fact n := by
  have hhead : lubellSum n [[0], [1], [0, 1]] =
      2 * (fact 1 * fact (n - 1)) + fact 2 * fact (n - 2) := by
    simp [lubellSum]; omega
  have hcoat : lubellSum n ((rangeFrom 2 (n - 2)).map (fun j => (List.range n).erase j)) =
      (n - 2) * (fact (n - 1) * fact 1) := by
    simp only [lubellSum, List.map_map]
    have hcongr : ((rangeFrom 2 (n - 2)).map
        ((fun X => fact X.length * fact (n - X.length)) ∘ fun j => (List.range n).erase j)) =
        (rangeFrom 2 (n - 2)).map (fun _ => fact (n - 1) * fact 1) := by
      apply List.map_congr_left
      intro j hj
      have ⟨_, hjn⟩ := mem_rangeFrom.mp hj
      have hlen := length_erase_range (n := n) (j := j) (by omega)
      simp only [Function.comp_apply, hlen]
      have : n - (n - 1) = 1 := by omega
      rw [this]
    rw [hcongr, sum_map_const_nat, length_rangeFrom]
  have hfn1 : n * (fact 1 * fact (n - 1)) = fact n := by
    have h := choose_mul_fact n 1 (by omega)
    rw [choose_one] at h; exact h
  have hfn2 : choose n 2 * (fact 2 * fact (n - 2)) = fact n :=
    choose_mul_fact n 2 (by omega)
  rw [extremalFamily, lubellSum_append, hhead, hcoat]
  have hsum : 2 * (fact 1 * fact (n - 1)) + fact 2 * fact (n - 2) +
      (n - 2) * (fact (n - 1) * fact 1) = fact n + fact 2 * fact (n - 2) := by
    rw [Nat.mul_comm (fact (n - 1)) (fact 1)]
    have : 2 * (fact 1 * fact (n - 1)) + (n - 2) * (fact 1 * fact (n - 1)) =
        n * (fact 1 * fact (n - 1)) := by
      rw [← Nat.add_mul]
      have : 2 + (n - 2) = n := by omega
      rw [this]
    omega
  rw [hsum, Nat.mul_add, hfn2, Nat.add_mul, Nat.one_mul]

/-- Exact sharp maximum theorem: upper bound holds for all legal families and is attained by F_n^*. -/
theorem strong_lubell_exact (n : Nat) (hn : 4 ≤ n) :
    (∀ F : List SetN, isLegal n F → choose n 2 * lubellSum n F ≤ (choose n 2 + 1) * fact n) ∧
    (isLegal n (extremalFamily n) ∧
      choose n 2 * lubellSum n (extremalFamily n) = (choose n 2 + 1) * fact n) :=
  ⟨strong_lubell_upper n hn, extremal_isLegal n hn, extremal_lubell n hn⟩

/-- Corollary: the Strong Conjecture implies the Weak Conjecture 1 + 1/(n+2) of arXiv:2612.37543v1. -/
theorem weak_lubell_of_strong (n : Nat) (hn : 4 ≤ n) (F : List SetN) (hF : isLegal n F) :
    (n + 2) * lubellSum n F ≤ (n + 3) * fact n := by
  have hup := strong_lubell_upper n hn F hF
  have hcmp : n + 2 ≤ choose n 2 := by
    have h2 := choose_two_mul n
    let u := n - 4
    have hnu : n = u + 4 := by omega
    rw [hnu] at h2 ⊢
    have : (u + 4) * (u + 4 - 1) = u * u + 7 * u + 12 := by
      have h3 : u + 4 - 1 = u + 3 := by omega
      rw [h3, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  have hmul : choose n 2 * ((n + 2) * lubellSum n F) ≤ choose n 2 * ((n + 3) * fact n) := by
    calc choose n 2 * ((n + 2) * lubellSum n F)
        = (n + 2) * (choose n 2 * lubellSum n F) := by
            rw [Nat.mul_left_comm]
      _ ≤ (n + 2) * ((choose n 2 + 1) * fact n) := Nat.mul_le_mul_left _ hup
      _ = ((n + 2) * choose n 2 + (n + 2)) * fact n := by
            rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      _ ≤ ((n + 2) * choose n 2 + choose n 2) * fact n :=
            Nat.mul_le_mul_right _ (Nat.add_le_add_left hcmp _)
      _ = choose n 2 * ((n + 3) * fact n) := by
            rw [← Nat.mul_assoc]
            congr 1
            rw [Nat.mul_comm (n + 2) (choose n 2)]
            have : choose n 2 * (n + 2) + choose n 2 = choose n 2 * (n + 3) := by
              rw [show n + 3 = (n + 2) + 1 by omega, Nat.mul_add (choose n 2) (n + 2) 1, Nat.mul_one]
            exact this
  exact Nat.le_of_mul_le_mul_left hmul (choose_pos (by omega))

#print axioms strong_lubell_upper
#print axioms extremal_isLegal
#print axioms extremal_lubell
#print axioms strong_lubell_exact
#print axioms weak_lubell_of_strong

end StrongLubell
