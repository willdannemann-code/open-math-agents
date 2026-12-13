import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open scoped BigOperators

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (hpq : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Nat.mul_le_mul hpq (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hprime, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Nat.mul_le_mul (hpq.trans ?_) ?_
    · simpa using (Nat.pow_le_pow_right hprime.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt hw _
  have hxpos : 0 < number xs := number_pos (primeCoordinates_left hcoord).1
  have hx : number b.minimum ≤ number xs := Nat.le_of_dvd hxpos (minimum_dvd hf)
  have hy' := tailMinimum_le_number ht
  rw [hy] at hy'
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  b.slots.findIdx? (fun s => !s.fixed)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

def bytesFromNat : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % 256 :: bytesFromNat n (v / 256)

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

theorem paletteModulus_dvd_of_matches {b : Box} {xs ys : Coordinates}
    (hmatch : b.Matches xs ys) :
    paletteModulus b ∣ 2 * number (xs ++ ys) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys) :=
  paletteModulus_dvd_append hmatch.1 ys

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

end OddWeirdSubproblems

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime

namespace OddWeirdRepeatedFinal

theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
  omega

theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩

theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal

namespace OddWeirdPowerLayers

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in

theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
    simp [f]

  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Nat.sub_add_cancel hs.le
  have hdiff {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have hmul := congrArg (· * r) hδ
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have hxp := hdiff hp
  have hyq := hdiff hq
  have hx : x + s = δ * p := Nat.sub_add_cancel hxp.le
  have hy : y + s = δ * q := Nat.sub_add_cancel hyq.le
  have hmain : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Nat.sub_pos_of_lt hs, Nat.sub_pos_of_lt hxp, Nat.sub_pos_of_lt hyq, by omega⟩

theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdefp : (u * p).Deficient) (hdefq : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, factor hp hup, primeSum hq] at he
  obtain ⟨hδ, hx, hy, hxy⟩ :=
    twoTail_factorization (reduced hp hup hdefp) (reduced hq huq hdefq) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at hxy
  have hxs : x + s = δ * p := Nat.sub_add_cancel (Nat.lt_of_sub_pos hx).le
  have hys : y + s = δ * q := Nat.sub_add_cancel (Nat.lt_of_sub_pos hy).le
  refine ⟨hδ, hx, hxy ▸ Nat.mul_pos hx hy, ⟨y, hxy.symm⟩, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.mul_le_mul_left δ hpq.le) s)
  · rw [hxs, Nat.mul_comm δ p, Nat.mul_div_cancel _ hδ]
  · rw [← hxy, Nat.mul_comm x y, Nat.mul_div_cancel _ hx, hys, Nat.mul_comm δ q,
      Nat.mul_div_cancel _ hδ]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, hup.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Nat.sub_add_cancel hs
  have hx := Nat.sub_add_cancel hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := Nat.gcd_dvd_left _ _
  have hσ : M ∣ s := Nat.gcd_dvd_right _ _
  have h2u : M ∣ 2 * u := Nat.sub_add_cancel hs ▸ Nat.dvd_add hd hσ
  have h2n : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (h2u.trans (dvd_mul_right _ p)).trans (dvd_mul_right _ q)
  have hσn : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (dvd_mul_right _ (p + 1))).trans (dvd_mul_right _ (q + 1))
  have hE : M ∣ E := by
    have hsub := Nat.dvd_sub hσn h2n
    rwa [he, Nat.add_sub_cancel_left] at hsub
  refine ⟨Nat.mod_eq_zero_of_dvd hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hgap : p + 2 ≤ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdp : (u * p).Deficient) (hdq : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (hepos : 0 < E) (hsize : u * p * q < B)
    (hcert : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have hp' : H + 1 ≤ p := h
  rcases hcert with hs | hf
  · exact hsize.not_ge (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
      ((Nat.add_le_add_right hp' 2).trans hgap)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, hsq, _, _⟩ := twoTail_dvd_of_excess hp hq hpq hup huq hdp hdq he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left D hp') s
    have hle := hf.trans ((Nat.mul_le_mul hx hx).trans hsq)
    have hDE : 0 < D * E := Nat.mul_pos hD hepos
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at hle
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (hlo : L ≤ p) (hpq : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (hsize : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (hcert : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases hcert with hsiz | hr
  · exact hsize.not_ge (hsiz.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have hy0 : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Nat.mul_le_mul_left D (hlo.trans hpq.le))
    have hD : D + s = 2 * u := Nat.sub_add_cancel hs
    have hx : x + s = D * L := Nat.sub_add_cancel hL.le
    have hy : y + s = D * q := Nat.sub_add_cancel hy0
    have hcross := hr.trans (Nat.mul_le_mul_left x hq)
    change s * (L + 1) ≤ x * q at hcross
    have hleft : s * (q + 1) ≤ y * L := by
      zify at hcross hx hy ⊢
      linear_combination hcross + (q : ℤ) * hx - (L : ℤ) * hy
    have hright : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have hmono := Nat.mul_le_mul_left y hlo
    omega

theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (huo : Odd u) (hpo : Odd p) (hqo : Odd q)
    (hdefp : (u * p).Deficient) (hC : C ≤ u * p * q)
    (hcover : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (hlow : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at hcover
  have ha : n < T := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq hpq hup huq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hdef : s * (p + 1) < 2 * (u * p) := by
    have hsum := hup.sum_divisors_mul
    have hpp : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at hsum
    rw [hpp, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at hdefp
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h.le
    rw [Nat.mul_add] at hdef
    nlinarith
  have hpD : s ≤ D * p := by
    have hh := congrArg (· * p) (Nat.sub_add_cancel hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at hdef
    nlinarith
  have hsubset : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · obtain ⟨hmod, h4⟩ := twoTail_excess_congruences hs huo hpo hqo he
      rcases hlow E hE hEC hmod h4 with ⟨t, ht, hsum⟩ | hrem
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), hsum⟩
      · exact (hrem (Nat.mod_eq_zero_of_dvd (twoTail_excess_affine hs hpD he))).elim
    · exact hcover E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, hsum⟩ := hsubset
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at hdiff
  dsimp [E] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter fun E => decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all fun E =>
    (List.range ((H - L) / 2 + 1)).all fun i =>
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q) (hp : 0 < p)
    (hhead : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (hsize : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (htail : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have hsum : T + u = s := Nat.sub_add_cancel hs
  have hmul := congrArg (· * p) hsum
  rw [Nat.add_mul] at hmul
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have hhead' : p * G + 2 * C ≤ T + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hpHi) _).trans hhead
  have hsize' : u + 2 * C ≤ (p + 1) * T + 1 :=
    hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.succ_le_succ hpLo)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at htail
  have htail' : q * G + 2 * C ≤ p * T + s + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hqHi) _).trans
      (htail.trans (by
        have hm := Nat.mul_le_mul_right T hpLo
        omega))
  let loss := 2 * C - 1
  have hLoss : loss + 1 = 2 * C := by dsimp [loss]; omega
  have hsizeLoss : u + loss ≤ (p + 1) * T := by omega
  have hscaled := Nat.mul_le_mul_left p hsizeLoss
  rw [Nat.mul_add, Nat.mul_comm p u] at hscaled
  have hLossScaled := Nat.le_mul_of_pos_left loss hp
  have hqSize : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have hstep : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Nat.mul_le_mul (Nat.succ_le_succ hpq.le) (Nat.le_add_right _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨hhead', hsize'⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨htail', hqSize⟩

theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (hpLo : L ≤ p) (hpHi : p ≤ H)
    (hok : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E hEC hmod h4
  by_cases hbit : (subsetBits seed).testBit E = true
  · exact Or.inl hbit
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, hEC, hmod, h4, hbit]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have himem : i ∈ List.range ((H - L) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at hok
  have check := List.all_eq_true.mp (List.all_eq_true.mp hok E hE) i himem
  exact of_decide_eq_true (by simpa only [hi] using check)

theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (hcore : PrimeCoordinates b.minimum)
    (hfull : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (hup : (number b.minimum).Coprime p) (huq : (number b.minimum).Coprime q)
    (huo : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q)
    (hdefp : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG hCu hCT hhead hsize htail hdata hdense hknown hrem
  have hsum := properSum_of_validCoordinates hcore
  have hs : u ≤ s := by
    have hs' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq hcore] at hs'
    change s = _ at hs'
    omega
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hcore hdata hCT hC hG hdense hknown
  have hCT' : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((List.take_append_drop k b.minimum).symm ▸ hcore :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have hdvd : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← List.take_append_drop k b.minimum, number_append]
      exact dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd (number_pos hcore.1) hdvd
    have hsmall := properSum_of_validCoordinates hp
    exact (hsmall.symm ▸ hCT).trans (sum_le_sum_of_subset hsub)
  have hd := (lowDensityOk_sound hnd hdense).mono hseed
  have hpqLift := liftPairOk_of_endpoints hC hs hpLo hpHi hqHi hpq hp.pos hhead hsize htail
  have hfullCover := knownTailLiftOk_sound hfull hC hG hCT' hd
    (hsum.symm ▸ hcover) hpqLift
  have hnum : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [hnum] at hfullCover
  apply twoTail_not_weird_of_filtered_band hp hq hpq hup huq huo hpo hqo hdefp
    (hCu.trans ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)))
    hfullCover
  dsimp only
  rw [← divisorSum_eq hcore]
  intro E hE hEC hM h4
  rcases twoTailRemaindersOk_sound hL hpo hpLo hpHi hrem E hEC hM h4 with hbit | hn
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · exact Or.inr hn

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (hodd : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [max_eq_right h] using nextThreshold_odd b
  · simpa only [max_eq_left h] using hodd

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p hstart hlt hp hpo
  let b : Box := ⟨ss, start, 2⟩
  have hthreshold : p < nextThreshold b := by
    by_contra! hn
    have hbase : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [max_eq_right hh] using nextThreshold_odd b
      · simpa only [max_eq_left hh] using hodd
    exact hlt.not_ge (firstAllowedOdd_le_prime hbase hpo hp (max_le hstart hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have hbound := threshold_odd_product_le hpo hthreshold hdef
  have heq := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at hbound
  change ((2 * m - s) + s) * p = (2 * m) * p at heq
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at heq
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (hpq : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (hmin : low ≤ p * q)
    (hbound : B ≤ u * low * L) (hsize : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have hlo : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      hbound.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left u hmin))
  have hpp : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp ha
  have hqq : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hq he
  constructor
  · by_contra! h
    have hp2 : p * p ≤ p ^ a := by
      simpa only [pow_two] using Nat.pow_le_pow_right hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ hL).trans hp2)) hqq
    exact hsize.not_ge (hlo.trans hh)
  · by_contra! h
    have hq2 : q * q ≤ q ^ e := by
      simpa only [pow_two] using Nat.pow_le_pow_right hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpp)
        ((Nat.mul_le_mul_left _ (hL.trans (by omega : p ≤ q))).trans hq2)
    exact hsize.not_ge (hlo.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hok : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at hok
  split at hok
  · exact closeBelow_of_ranked_minimum_ge hodd ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨huo, hL, hforce, hheadCut⟩, hf⟩, hband⟩ := hok
  intro xs ys ⟨hfit, ht, hlen⟩ hv hsize hw hprim
  have hxs : xs = b.minimum := bandCoordinates_eq_of_fixed hfit hf
  subst xs
  have hyLen := hlen.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at hyLen
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at hyLen
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨hpLo, hp3, hp, hpo, ha, hpq, hq3, hq, hqo, he, _⟩ := ht
  have hnum : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [hnum] at hsize hw hprim
  have hfloor : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have ht' : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨hpLo, hp3, hp, hpo, by decide, hpq, hq3, hq, hqo, by decide, trivial⟩
    have h := tailPrimeFloor_product_le hodd ht' (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one hpLo hpq hp.pos hq.pos ha he hfloor hforce hsize
  simp only [pow_one] at hsize hw hprim
  have hpq' : p < q := by omega
  have hvCore := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq hvCore
  have hu : 0 < u := number_pos hvCore.1
  have hxsCoprime {r : ℕ} (hr : r.Prime) (hmem : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr hvCore.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (r, 1) hmem).ne.symm
  have hup := hxsCoprime hp (by simp)
  have huq := hxsCoprime hq (by simp)
  have hdefp : (u * p).Deficient := by
    apply hprim
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hp.pos) hq.one_lt⟩
  have hdefq : (u * q).Deficient := by
    apply hprim
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have hpos : 0 < E := Nat.sub_pos_of_lt ha
  have hexcess : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hpHi : p ≤ H := twoTail_head_le_of_certificate hp hq hpq' hpq hup huq hdefp hdefq
    hexcess hpos hsize (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at hband
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
  obtain ⟨⟨⟨⟨⟨hC, hG, hCu, hCT, hhead, hsizeLift, htail, htailCut⟩,
    hdata⟩, hdens⟩, hknown⟩, hrem⟩ := hband
  have hexcess' : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq hpq' hup huq]
    exact hexcess
  have hqHi := twoTail_larger_le_of_certificate hpLo hpq' hdef.le hL hpos hsize hexcess' htailCut
  exact twoTail_no_weird_of_prefix_band hvCore hv hup huq huo hodd hp hq hpo hqo
    hpLo hpHi hqHi hpq' hdefp
    hC hG hCu hCT hhead hsizeLift htail hdata hdens hknown hrem hw

def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hok : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hdef⟩, hcheck⟩ := hok
  apply closeBelow_twoTailStart hr hodd hdef
  have h2 : 1 < twoTailStart b :=
    hnext.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd hodd
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ hcheck
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using hdef

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact twoTailBandOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def threeTailHeadOk (B : ℕ) (ss : List Slot) (p : ℕ) (hint : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let b : Box := ⟨ss ++ [⟨p, 1, false⟩], p + 2, 2⟩
  !mayBeOddPrime p ||
    decide (B ≤ number b.minimum * (tailPrimeFloor b.next 2).prod) ||
    decide (2 * number (ss.map Slot.minimum) * p ≤ divisorSum (ss.map Slot.minimum) * (1 + p)) ||
    exponentCapOk B b ||
    twoTailBandOk B b hint.1 hint.2.1 hint.2.2.1 hint.2.2.2

private theorem threeTailHeadOk_closes {B p : ℕ} {ss : List Slot} {hint : ℕ × ℕ × ℕ × ℕ}
    (hp : p.Prime) (ho : Odd p)
    (h : threeTailHeadOk B ss p hint = true) :
    (⟨ss ++ [⟨p, 1, false⟩], p + 2, 2⟩ : Box).ClosedBelow B := by
  have hp2 : 1 < p + 2 := by omega
  have ho2 : Odd (p + 2) := by
    obtain ⟨i, hi⟩ := ho
    exact ⟨i + 1, by omega⟩
  simp only [threeTailHeadOk, mayBeOddPrime_of_prime hp, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((hsize | hmin) | hcap) | hband
  · exact closeBelow_of_ranked_minimum_ge ho2 hsize
  · exact closedBelow_of_closed (close_nondeficient_squarefree_prefix (by decide) hmin) B
  · exact exponentCapOk_closes hp2 ho2 hcap
  · exact twoTailBandOk_closes hp2 ho2 hband

def threeTailHeadsOk (B : ℕ) (b : Box) (hints : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let start := twoTailStart b
  let stop := start + 2 * hints.length
  decide (b.remaining = 3 ∧ divisorSum b.minimum < 2 * number b.minimum ∧
    B ≤ number b.minimum * tailMinimum stop 3) &&
  hints.zipIdx.all (fun ⟨hint, i⟩ => threeTailHeadOk B b.slots (start + 2 * i) hint)

theorem threeTailHeadsOk_closes {B : ℕ} {b : Box} {hints : List (ℕ × ℕ × ℕ × ℕ)}
    (hodd : Odd b.next) (hok : threeTailHeadsOk B b hints = true) : b.ClosedBelow B := by
  simp only [threeTailHeadsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hr, hdef, hsize⟩, hheads⟩ := hok
  rcases b with ⟨ss, next, r⟩
  change r = 3 at hr
  subst r
  let b : Box := ⟨ss, next, 3⟩
  let start := twoTailStart b
  have hbase : Odd (max next (nextThreshold b)) := by
    rcases le_total next (nextThreshold b) with h | h
    · simpa only [max_eq_right h] using nextThreshold_odd b
    · simpa only [max_eq_left h] using hodd
  have hstart : Odd start := firstAllowedOdd_odd hbase 32
  apply closeBelow_jump_next (stop := start)
  swap
  · intro p hlo hhi hp hop
    have hlt : p < nextThreshold b := by
      by_contra! h
      exact hhi.not_ge (firstAllowedOdd_le_prime hbase hop hp (max_le hlo h) 32)
    have hbound := threshold_odd_product_le hop hlt hdef
    have hmul := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
    apply closedBelow_of_closed
    apply close_nondeficient_squarefree_prefix (by decide)
    let u := number (ss.map Slot.minimum)
    let s := divisorSum (ss.map Slot.minimum)
    change (2 * u - s) * p ≤ s at hbound
    change ((2 * u - s) + s) * p = (2 * u) * p at hmul
    change 2 * u * p ≤ s * (1 + p)
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one]
    omega
  apply closeBelow_jump_next (stop := start + 2 * hints.length)
  · exact closeBelow_of_minimum_ge hsize
  · intro p hlo hhi hp hop
    let i := (p - start) / 2
    have hi : start + 2 * i = p := by
      obtain ⟨a, ha⟩ := hstart
      obtain ⟨c, hc⟩ := hop
      change start = 2 * a + 1 at ha
      dsimp [i]
      omega
    have hil : i < hints.length := by omega
    have hmem : (hints[i], i) ∈ hints.zipIdx := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa using hil, ?_⟩
      simp [List.getElem_zipIdx]
    have hhead := hheads _ hmem
    change threeTailHeadOk B ss (start + 2 * i) hints[i] = true at hhead
    rw [hi] at hhead
    exact threeTailHeadOk_closes hp hop hhead

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readThreeTailHints : ℕ → List ℕ → Option ((List (ℕ × ℕ × ℕ × ℕ)) × List ℕ)
  | 0, rest => some ([], rest)
  | count + 1, source => do
    let (H, rest) ← readVarNat 64 source
    let (hint, rest) ←
      if H = 0 then some ((0, 0, 0, 0), rest)
      else do
        let (Q, rest) ← readVarNat 64 rest
        let (G, rest) ← readVarNat 64 rest
        let (k, rest) ← readVarNat 64 rest
        some ((H, Q, G, k), rest)
    let (hints, rest) ← readThreeTailHints count rest
    some (hint :: hints, rest)

private def readThreeTailHeadPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 131 :: 0 :: rest => do
    let (count, rest) ← readVarNat 64 rest
    let (hints, rest) ← readThreeTailHints count rest
    if Odd b.next ∧ threeTailHeadsOk B b hints = true then some (true, rest) else none
  | _ => (twoTailPruning B).verify b data

def threeTailHeadPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readThreeTailHeadPruning B
  sound := by
    intro b data tail h
    unfold readThreeTailHeadPruning at h
    split at h
    · obtain ⟨⟨count, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨hints, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact threeTailHeadsOk_closes hok.1 hok.2
      · contradiction
    · exact (twoTailPruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def maxIncrement (s : Slot) (room : ℕ) : ℕ :=
  if s.fixed then 0 else Nat.log s.prime room

private def sharedExponentBudgetAux (done : Coordinates) (room : ℕ) : List Slot → Bool
  | [] => capNonabundant done
  | s :: ss =>
    capNonabundant (done ++ (s :: ss).map (exponentCapSlot room)) ||
      (List.range (maxIncrement s room + 1)).all fun e =>
        sharedExponentBudgetAux (done ++ [(s.prime, s.exponent + e)])
          (room / s.prime ^ e) ss

def sharedExponentBudgetOk (B : ℕ) (b : Box) : Bool :=
  sharedExponentBudgetAux [] (exponentBudget B b) (exponentCapSlots b)

private theorem indexProduct_append (as bs : Coordinates) :
    indexProduct (as ++ bs) = indexProduct as * indexProduct bs := by
  simp [indexProduct, List.prod_append]

private theorem indexProduct_le_two {cs : Coordinates} (h : capNonabundant cs = true) :
    indexProduct cs ≤ 2 := by
  have hsum : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true h : divisorSum cs ≤ 2 * number cs)
  unfold indexProduct
  rw [coordinate_index_eq]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  by_cases hz : (number cs : ℚ) = 0 <;> simp [hz]

private theorem sharedExponentBudgetAux_sound {ss : List Slot} {xs : Coordinates}
    (hf : List.Forall₂ NumericalFit ss xs) {done : Coordinates} {room : ℕ}
    (hc : exponentCost ss xs ≤ room)
    (hok : sharedExponentBudgetAux done room ss = true) :
    indexProduct (done ++ xs) ≤ 2 := by
  induction hf generalizing done room with
  | nil => exact indexProduct_le_two (by simpa [sharedExponentBudgetAux] using hok)
  | @cons s x ss xs hx hf ih =>
    rw [sharedExponentBudgetAux, Bool.or_eq_true] at hok
    rcases hok with hcap | hsplit
    · rw [indexProduct_append]
      refine (mul_le_mul_of_nonneg_left (indexProduct_cap (.cons hx hf) hc)
        (coordinate_prod_nonneg done)).trans ?_
      change indexProduct done * indexProduct ((s :: ss).map (exponentCapSlot room)) ≤ 2
      rw [← indexProduct_append]
      exact indexProduct_le_two hcap
    · let e := x.2 - s.exponent
      have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
      have hpow : 0 < s.prime ^ e := pow_pos hp _
      have htailPos := (cost_pos_and_bound hf).2.1
      change s.prime ^ e * exponentCost ss xs ≤ room at hc
      have hcharge : exponentCost ss xs ≤ room / s.prime ^ e :=
        (Nat.le_div_iff_mul_le hpow).2 (by rw [Nat.mul_comm]; exact hc)
      have he : e ≤ maxIncrement s room := by
        cases hfix : s.fixed
        · simpa [maxIncrement, hfix] using
            Nat.le_log_of_pow_le hx.1 ((Nat.le_mul_of_pos_right _ htailPos).trans hc)
        · simp [maxIncrement, hfix, e, hx.2.2.2 hfix]
      have hbranch := List.all_eq_true.mp hsplit e
        (List.mem_range.mpr (Nat.lt_succ_of_le he))
      let y := (s.prime, s.exponent + e)
      have hhead : index x.1 x.2 ≤ index y.1 y.2 :=
        index_le_of_numericalFit hx (Nat.add_sub_of_le hx.2.2.1).ge
      have hbound : indexProduct (done ++ y :: xs) ≤ 2 := by
        simpa only [List.append_assoc, List.singleton_append] using ih hcharge hbranch
      have hmono : indexProduct (done ++ x :: xs) ≤ indexProduct (done ++ y :: xs) := by
        rw [indexProduct_append, indexProduct_append]
        apply mul_le_mul_of_nonneg_left _ (coordinate_prod_nonneg done)
        exact mul_le_mul_of_nonneg_right hhead (coordinate_prod_nonneg xs)
      exact hmono.trans hbound

theorem sharedExponentBudgetOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next)
    (hodd : Odd b.next) (hok : sharedExponentBudgetOk B b = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have hf := numericalFit_of_matches hnext hodd hmatch
  have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ exponentBudget B b := by
    obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
    unfold exponentBudget
    rw [← exponentCapSlots_minimum_eq]
    apply (Nat.le_div_iff_mul_le hpos).2
    rw [Nat.mul_comm]
    exact hbound.trans (by omega)
  have h := sharedExponentBudgetAux_sound hf hcost hok
  change indexProduct (xs ++ ys) ≤ 2 at h
  unfold indexProduct at h
  rw [coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readSharedExponentPruning {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 132 :: 0 :: tail =>
    if 1 < b.next ∧ Odd b.next ∧ sharedExponentBudgetOk B b = true then
      some (true, tail)
    else none
  | _ => fallback.verify b data

def sharedExponentPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readSharedExponentPruning fallback
  sound := by
    intro b data tail h
    unfold readSharedExponentPruning at h
    split at h
    · split at h
      · rename_i hok
        exact sharedExponentBudgetOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

open scoped BigOperators

namespace OddWeirdSubproblems

theorem fang_multiplicative_mean {qs : List ℕ} {z : ℕ}
    (hprod : qs.prod ≤ z ^ qs.length) :
    (z + 1) ^ qs.length * qs.prod ≤ z ^ qs.length * (qs.map (· + 1)).prod := by
  by_cases hn : qs.length = 0
  · simp [List.length_eq_zero_iff.mp hn]
  let q (i : Fin qs.length) : ℝ := qs[i.val]
  let P : ℝ := ∏ i : Fin qs.length, q i
  let D : ℝ := ∏ i : Fin qs.length, (q i + 1)
  let w : ℝ := (qs.length : ℝ)⁻¹
  let p : ℝ := P ^ w
  let d : ℝ := D ^ w
  have hq (i : Fin qs.length) : 0 ≤ q i := Nat.cast_nonneg _
  have hq1 (i : Fin qs.length) : 0 < q i + 1 :=
    add_pos_of_nonneg_of_pos (hq i) zero_lt_one
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => hq i
  have hD0 : 0 < D := Finset.prod_pos fun i _ => hq1 i
  have hd0 : 0 < d := Real.rpow_pos_of_pos hD0 w
  have hw0 : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (fun i _ => hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => w) f
      (fun _ _ => hw0) hw (fun i _ => hf i)
  have hratio := mean_le (fun i => q i / (q i + 1))
    (fun i => div_nonneg (hq i) (hq1 i).le)
  have hcomplement := mean_le (fun i => 1 / (q i + 1))
    (fun i => div_nonneg zero_le_one (hq1 i).le)
  rw [Finset.prod_div_distrib, Real.div_rpow hP0 hD0.le] at hratio
  rw [Finset.prod_div_distrib, Finset.prod_const_one, Real.div_rpow zero_le_one hD0.le,
    Real.one_rpow] at hcomplement
  have hsum :
      (∑ i : Fin qs.length, w * (q i / (q i + 1))) +
        (∑ i : Fin qs.length, w * (1 / (q i + 1))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin qs.length, w := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← add_div, div_self (hq1 i).ne', mul_one]
      _ = 1 := hw
  have hmean : p + 1 ≤ d := by
    rw [← one_mul d, ← div_le_iff₀ hd0, add_div]
    exact (add_le_add hratio hcomplement).trans_eq hsum
  have hP : P = (qs.prod : ℝ) := by
    change (∏ i : Fin qs.length, (qs[i.val] : ℝ)) = _
    rw [← Nat.cast_prod (fun i : Fin qs.length => qs[i.val]) Finset.univ,
      Fin.prod_univ_getElem]
  have hD : D = ((qs.map Nat.succ).prod : ℝ) := by
    let shifted (i : Fin qs.length) : ℕ := qs[i.val].succ
    have hshifted : (∏ i, shifted i) = (qs.map Nat.succ).prod :=
      Fin.prod_univ_fun_getElem qs Nat.succ
    calc
      D = ∏ i, (shifted i : ℝ) := by simp only [D, shifted, q, Nat.cast_succ]
      _ = ((∏ i, shifted i) : ℕ) := (Nat.cast_prod shifted Finset.univ).symm
      _ = ((qs.map Nat.succ).prod : ℝ) := congrArg (fun x : ℕ => (x : ℝ)) hshifted
  have hz0 : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
  have hPz : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast hprod
  have hpz : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow hP0 hPz hw0
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast hz0 hn
  have hlinear : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right hpz _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := mul_le_mul_of_nonneg_left hmean hz0
  have hpowered := pow_le_pow_left₀
    (mul_nonneg (add_nonneg hz0 zero_le_one) (Real.rpow_nonneg hP0 w)) hlinear qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at hpowered
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow hP0 hn,
    Real.rpow_inv_natCast_pow hD0.le hn, hP, hD] at hpowered
  exact_mod_cast hpowered

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def exponentOneCoordinates (qs : List ℕ) : Coordinates :=
  qs.map fun q => (q, 1)

private theorem number_exponentOneCoordinates (qs : List ℕ) :
    number (exponentOneCoordinates qs) = qs.prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [show exponentOneCoordinates (q :: qs) = (q, 1) :: exponentOneCoordinates qs from rfl]
    rw [number_cons, pow_one, ih, List.prod_cons]

private theorem divisorSum_exponentOneCoordinates (qs : List ℕ) :
    divisorSum (exponentOneCoordinates qs) = (qs.map (· + 1)).prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change powerSum q 1 * divisorSum (exponentOneCoordinates qs) = _
    rw [ih, List.map_cons, List.prod_cons]
    have hs : powerSum q 1 = q + 1 := by simp [powerSum, Nat.add_comm]
    rw [hs]

theorem not_deficient_of_tail_mean {fs : Coordinates} {qs : List ℕ} {z : ℕ}
    (hv : PrimeCoordinates (fs ++ qs.map fun q => (q, 1))) (hz : 0 < z)
    (hprod : qs.prod ≤ z ^ qs.length)
    (hlower : 2 * number fs * z ^ qs.length ≤ divisorSum fs * (z + 1) ^ qs.length) :
    ¬ (number (fs ++ qs.map fun q => (q, 1))).Deficient := by
  have hi := (Nat.mul_le_mul_right qs.prod hlower).trans
    (by simpa only [Nat.mul_assoc] using
      Nat.mul_le_mul_left (divisorSum fs) (fang_multiplicative_mean hprod))
  have hsum : 2 * (number fs * qs.prod) ≤ divisorSum fs * (qs.map (· + 1)).prod := by
    have hc : 2 * (number fs * qs.prod) * z ^ qs.length ≤
        divisorSum fs * (qs.map (· + 1)).prod * z ^ qs.length := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hi
    exact le_of_mul_le_mul_right hc (pow_pos hz _)
  rw [deficient_iff_divisorSum_lt hv, not_lt, number_append, divisorSum_append]
  change 2 * (number fs * number (exponentOneCoordinates qs)) ≤
    divisorSum fs * divisorSum (exponentOneCoordinates qs)
  simpa only [number_exponentOneCoordinates, divisorSum_exponentOneCoordinates] using hsum

private theorem primeCoordinates_of_primes_eq {xs ys : Coordinates}
    (heq : xs.map Prod.fst = ys.map Prod.fst) (hv : PrimeCoordinates ys) :
    PrimeCoordinates xs := by
  have hprime (cs : Coordinates) :
      (∀ x ∈ cs, Nat.Prime x.1) ↔ ∀ p ∈ cs.map Prod.fst, Nat.Prime p := by simp
  have hordered (cs : Coordinates) :
      cs.Pairwise (fun x y => x.1 < y.1) ↔ (cs.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  exact ⟨(hprime xs).mpr (heq.symm ▸ (hprime ys).mp hv.1),
    (hordered xs).mpr (heq.symm ▸ (hordered ys).mp hv.2)⟩

private theorem number_exponentOne_dvd {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    number (exponentOneCoordinates (ys.map Prod.fst)) ∣ number ys := by
  induction ys generalizing p with
  | nil => simp [exponentOneCoordinates]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, _, he, ht⟩ := h
    change q ^ 1 * number (exponentOneCoordinates (ys.map Prod.fst)) ∣
      q ^ e * number ys
    exact Nat.mul_dvd_mul (pow_dvd_pow _ he) (ih ht)

def oldDecrementTailMeanOk (B : ℕ) (b : Box) (i z : ℕ) : Bool :=
  let m := number b.minimum
  let ds := decrement b.minimum i
  let k := b.remaining
  decide (0 < z ∧ number ds < m ∧ B ≤ m * (z ^ k + 1) ∧
    2 * number ds * z ^ k ≤ divisorSum ds * (z + 1) ^ k)

theorem oldDecrementTailMeanOk_closes {B : ℕ} {b : Box} {i z : ℕ}
    (hok : oldDecrementTailMeanOk B b i z = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  unfold oldDecrementTailMeanOk at hok
  obtain ⟨hz, hdec, hB, hsum⟩ := of_decide_eq_true hok
  let qs := ys.map Prod.fst
  let ds := decrement b.minimum i
  let ys' := exponentOneCoordinates qs
  have hymap : ys'.map Prod.fst = ys.map Prod.fst := by
    simp [ys', qs, exponentOneCoordinates, List.map_map, Function.comp_def]
  have hminmap : b.minimum.map Prod.fst = xs.map Prod.fst := by
    have matchesPrimes {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
        (ss.map Slot.minimum).map Prod.fst = xs.map Prod.fst := by
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, Slot.minimum, h.2.1, ih]
    exact matchesPrimes hmatch.1
  have hv' : PrimeCoordinates (ds ++ ys') := by
    refine primeCoordinates_of_primes_eq ?_ hv
    simp only [List.map_append, ds, decrement_primes, hminmap, hymap]
  have hxs : number b.minimum ∣ number xs := minimum_dvd hmatch.1
  have hys : number ys' ∣ number ys := number_exponentOne_dvd hmatch.2.1
  have hxsle := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) hxs
  have hyspos : 0 < number ys := number_pos (fun p hp => hv.1 p (List.mem_append_right _ hp))
  have hysle := Nat.le_of_dvd hyspos hys
  have hys'pos : 0 < number ys' :=
    number_pos (fun p hp => hv'.1 p (List.mem_append_right _ hp))
  have hbound : qs.prod ≤ z ^ qs.length := by
    rw [← number_exponentOneCoordinates qs]
    change number ys' ≤ z ^ qs.length
    have hq : qs.length = b.remaining := by simpa [qs] using hmatch.2.2
    rw [hq]
    by_contra! hlarge
    apply hsize.not_ge
    rw [number_append]
    exact hB.trans (Nat.mul_le_mul hxsle ((Nat.succ_le_of_lt hlarge).trans hysle))
  have hdvd : number (ds ++ ys') ∣ number (xs ++ ys) := by
    rw [number_append, number_append]
    exact Nat.mul_dvd_mul ((decrement_dvd _ _).trans hxs) hys
  have hlt : number (ds ++ ys') < number (xs ++ ys) := by
    rw [number_append, number_append]
    exact (Nat.mul_lt_mul_of_pos_right hdec hys'pos).trans_le (Nat.mul_le_mul hxsle hysle)
  have hnondef := not_deficient_of_tail_mean hv' hz hbound (by
    simpa only [qs, List.length_map, hmatch.2.2] using hsum)
  exact hnondef (hproper _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 133 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (z, tail) ← readVarNat 64 tail
    if oldDecrementTailMeanOk B b i z then some (true, tail) else none
  | _ => fallback.verify b data

def tailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readTailMeanPruning fallback
  sound := by
    intro b data tail h
    unfold readTailMeanPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨z, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact oldDecrementTailMeanOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private theorem prod_le_power {ps : List ℕ} {z : ℕ} (h : ∀ p ∈ ps, p ≤ z) :
    ps.prod ≤ z ^ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem tailExponentPositive {ys : Coordinates} {p : ℕ} (ht : TailFits p ys) :
    ∀ y ∈ ys, 0 < y.2 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨q, e⟩ := y
      obtain ⟨_, _, _, _, he, ht⟩ := ht
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact he
      · exact ih ht x hx

theorem dropLastTailMean_closes {B z : ℕ} {b : Box}
    (hr : 0 < b.remaining) (hz : 0 < z)
    (hB : B ≤ number b.minimum * (z ^ b.remaining + 1))
    (hsum : 2 * number b.minimum * z ^ (b.remaining - 1) ≤
      divisorSum b.minimum * (z + 1) ^ (b.remaining - 1)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize _ hproper
  have hne : ys ≠ [] := by
    intro h
    rw [h] at hmatch
    have := hmatch.2.2
    simp at this
    omega
  let zs := ys.dropLast
  let last := ys.getLast hne
  have hsplit : zs ++ [last] = ys := List.dropLast_concat_getLast hne
  have hlast : last ∈ ys := by
    rw [← hsplit]
    simp
  have hp : last.1.Prime := hv.1 last (List.mem_append_right _ hlast)
  have he := tailExponentPositive hmatch.2.1 last hlast
  have hsub {y : ℕ × ℕ} (hy : y ∈ zs) : y ∈ ys := List.dropLast_subset _ hy
  have hvz : PrimeCoordinates (xs ++ zs) := by
    apply primeCoordinates_left (ys := [last])
    rw [List.append_assoc, hsplit]
    exact hv
  let ps := zs.map Prod.fst
  let slots := zs.map fun y => (⟨y.1, 1, false⟩ : Slot)
  have hfits : List.Forall₂ Slot.Fits slots zs := by
    change List.Forall₂ Slot.Fits (zs.map fun y => ⟨y.1, 1, false⟩) zs
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    intro y hy
    exact ⟨hvz.1 y (List.mem_append_right xs hy), rfl,
      tailExponentPositive hmatch.2.1 y (hsub hy), by simp⟩
  have hbases : slots.map Slot.minimum = ps.map (fun q => (q, 1)) := by
    simp [slots, ps, Slot.minimum, List.map_map, Function.comp_def]
  have hproduct : number (slots.map Slot.minimum) = ps.prod := by
    rw [hbases]
    simp [number, List.map_map, Function.comp_def]
  have hvalid : PrimeCoordinates (b.minimum ++ ps.map (fun q => (q, 1))) := by
    rw [← hbases]
    simpa only [Box.minimum, List.map_append] using minimum_valid (List.rel_append hmatch.1 hfits) hvz
  have hminDvd := minimum_dvd hmatch.1
  have hbaseDvd : ps.prod ∣ number zs := hproduct ▸ minimum_dvd hfits
  have hxsPos : 0 < number xs := number_pos (primeCoordinates_left hv).1
  have hzsPos : 0 < number zs :=
    number_pos fun y hy => hvz.1 y (List.mem_append_right xs hy)
  have hminLe := Nat.le_of_dvd hxsPos hminDvd
  have hbaseLe := Nat.le_of_dvd hzsPos hbaseDvd
  have hpLe : last.1 ≤ last.1 ^ last.2 := by
    simpa using Nat.pow_le_pow_right hp.pos he
  have hfullBase : ps.prod * last.1 ≤ number ys := by
    rw [← hsplit, number_append]
    exact Nat.mul_le_mul hbaseLe (by simpa [number] using hpLe)
  have hroom : ps.prod * last.1 ≤ z ^ b.remaining := by
    by_contra! hlarge
    apply hsize.not_ge
    rw [number_append]
    exact hB.trans (Nat.mul_le_mul hminLe ((Nat.succ_le_of_lt hlarge).trans hfullBase))
  have hlen : ps.length = b.remaining - 1 := by
    simp [ps, zs, hmatch.2.2]
  have hprefixRoom : ps.prod ≤ z ^ ps.length := by
    by_contra! hlarge
    have hzlast : z < last.1 := by
      by_contra! hlz
      apply hlarge.not_ge
      apply prod_le_power
      intro p hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      have hnext := (List.pairwise_append.mp hv.2).2.1.rel_dropLast_getLast hy
      exact hnext.le.trans hlz
    have hpow : z ^ b.remaining = z ^ ps.length * z := by
      have hr' : b.remaining = ps.length + 1 := by omega
      rw [hr', pow_succ]
    rw [hpow] at hroom
    exact hroom.not_gt ((Nat.mul_lt_mul_of_pos_right hlarge hz).trans_le
      (Nat.mul_le_mul_left _ hzlast.le))
  have hnondef := not_deficient_of_tail_mean hvalid hz hprefixRoom (by simpa only [hlen] using hsum)
  have hdvd : number (b.minimum ++ ps.map (fun q => (q, 1))) ∣ number (xs ++ ys) := by
    rw [← hbases, number_append, hproduct, number_append, ← hsplit, number_append]
    exact Nat.mul_dvd_mul hminDvd (dvd_mul_of_dvd_left hbaseDvd _)
  have htailLt : number zs < number ys := by
    rw [← hsplit, number_append]
    have hpPow : 1 < number [last] := hp.one_lt.trans_le (by simpa [number] using hpLe)
    simpa using Nat.mul_lt_mul_of_pos_left hpPow hzsPos
  have hlt : number (b.minimum ++ ps.map (fun q => (q, 1))) < number (xs ++ ys) := by
    rw [← hbases, number_append, hproduct, number_append]
    exact (Nat.mul_le_mul hminLe hbaseLe).trans_lt
      (Nat.mul_lt_mul_of_pos_left htailLt hxsPos)
  exact hnondef (hproper _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

def dropLastTailMeanOk (B : ℕ) (b : Box) (z : ℕ) : Bool :=
  decide (0 < b.remaining ∧ 0 < z ∧ B ≤ number b.minimum * (z ^ b.remaining + 1) ∧
    2 * number b.minimum * z ^ (b.remaining - 1) ≤
      divisorSum b.minimum * (z + 1) ^ (b.remaining - 1))

theorem dropLastTailMeanOk_closes {B z : ℕ} {b : Box}
    (hok : dropLastTailMeanOk B b z = true) : b.ClosedBelow B := by
  obtain ⟨hr, hz, hB, hsum⟩ := of_decide_eq_true hok
  exact dropLastTailMean_closes hr hz hB hsum

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readDropLastTailMean {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 134 :: 0 :: tail => do
    let (z, tail) ← readVarNat 64 tail
    if dropLastTailMeanOk B b z then some (true, tail) else none
  | _ => fallback.verify b data

def dropLastTailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readDropLastTailMean fallback
  sound := by
    intro b data tail h
    unfold readDropLastTailMean at h
    split at h
    · obtain ⟨⟨z, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact dropLastTailMeanOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

private theorem fixed_core_eq {ss : List Slot} {xs : Coordinates}
    (hfits : List.Forall₂ Slot.Fits ss xs)
    (hfixed : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction hfits with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have he : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hfixed s (by simp))).symm
    simp [he, ih (fun t ht => hfixed t (List.mem_cons_of_mem _ ht))]

def boundedTailPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  b.slots.all Slot.fixed && data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G && lowModulusOk data.seed data.low (paletteModulus b) &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T (tailPrimeFloor b.next b.remaining) ceilings

theorem boundedTailPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ} {ceilings : List ℕ}
    (hok : boundedTailPaletteOk B b G k ceilings = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  have hmod := paletteModulus_dvd_of_matches hmatch
  simp only [boundedTailPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hfixed, hdata⟩, hliftlow⟩, hlowmod⟩, hP, hodd, hG, hC, hCm, hpre, hCT,
    hratio⟩, hknown⟩, hfresh⟩ := hok
  have he := fixed_core_eq hmatch.1 hfixed
  change xs = b.minimum at he
  subst xs
  let data := buildCentralCover (b.minimum.take k)
  have hvmin := primeCoordinates_left hv
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvmin hdata hpre hC hG hliftlow hknown
  have hT := properSum_of_validCoordinates hvmin
  have htail : knownTailLiftOk data.low G b.minimum ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize le_rfl le_rfl hCT hratio hfresh
  have hdense := (lowDensityOk_sound hnd hliftlow).mono hseed
  have hfull := knownTailLiftOk_sound hv hC hG (hT.symm ▸ hCT) hdense (hT.symm ▸ hcover) htail
  have hdiv : number b.minimum ∣ number (b.minimum ++ ys) := by
    rw [number_append]
    exact dvd_mul_right _ _
  have hsub := properDivisors_subset_of_dvd hw.1.pos hdiv
  apply hw.2
  rw [divisorSum_eq hv] at hmod
  apply pseudoperfect_of_central_and_modulus hw.1
    (hCm.trans (Nat.le_of_dvd hw.1.pos hdiv)) hfull _ hmod.1 hmod.2
  intro x hx hdx
  obtain ⟨s, hss, hsum⟩ := lowModulusOk_sound hnd hlowmod x hx hdx
  exact ⟨s, hss.trans (hseed.trans hsub), hsum⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readBoundedTailPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 136 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    if boundedTailPaletteOk B b G k ceilings then some (true, tail) else none
  | _ => fallback.verify b data

def boundedTailPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readBoundedTailPalette fallback
  sound := by
    intro b data tail h
    unfold readBoundedTailPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact boundedTailPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromData hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readCofactorPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 137 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    let (residues, tail) ← readLengthPrefixed tail
    if cofactorPaletteOk B b G k ceilings residues then some (true, tail) else none
  | _ => fallback.verify b data

def cofactorPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readCofactorPalette fallback
  sound := by
    intro b data tail h
    unfold readCofactorPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨residues, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact cofactorPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkCofactorPaletteBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (fallback : BoundedBranchPruning B) (hcuts : ClosedBelowCuts B cuts)
    (fuel count value : ℕ) (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
      (cofactorPalettePruning (boundedTailPalettePruning
        (dropLastTailMeanPruning (tailMeanPruning (sharedExponentPruning fallback)))))
      fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems
namespace OddWeirdSubproblems

private theorem oddPrimesBelowThirtyThree {p : ℕ} (hp : p.Prime) (hlt : p < 33)
    (h2 : p ≠ 2) :
    p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  have checked : ∀ i : Fin 33, i.val.Prime → i.val ≠ 2 →
      i.val ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide
  exact checked ⟨p, hlt⟩ hp h2

theorem fangSupportPrefix_of_divisibility {n next : ℕ} {ps : List ℕ}
    (ho : Odd n) (hnext : next ≤ 33)
    (hvalid : ps.all (fun p => decide (p.Prime ∧ 3 ≤ p ∧ p < next)) = true)
    (hdiv : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
      p < next → (p ∣ n ↔ p ∈ ps)) :
    n.primeFactors.filter (· < next) = ps.toFinset := by
  ext p
  rw [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hmem, hlt⟩
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hd := Nat.dvd_of_mem_primeFactors hmem
    have h2' : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hd)
    exact (hdiv p (oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) h2') hlt).mp hd
  · intro hmem
    obtain ⟨hp, h3, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hvalid p hmem)
    have hp' := oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) (by omega)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (hdiv p hp' hlt).mpr hmem, ho.pos.ne'⟩, hlt⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem pseudoperfect_of_fangSpecifiedPrefix {n next remaining : ℕ} {ss : List Slot}
    (root : Box.ClosedBelow ⟨ss, next, remaining⟩ (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient)
    (hfits : ∀ s ∈ ss, Slot.Fits s (s.prime, n.factorization s.prime)) (hnext : 2 < next)
    (hcard : n.primeFactors.card = ss.length + remaining)
    (hsorted : (ss.map Slot.prime).Pairwise (· < ·))
    (hprefix : n.primeFactors.filter (· < next) = (ss.map Slot.prime).toFinset) :
    n.Pseudoperfect := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ ss.map Slot.prime ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← hprefix, Finset.mem_filter]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, Finset.mem_filter]
  have hsort : n.primeFactors.sort = (ss.map Slot.prime) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨hsorted, tailPrimes.sortedLT_sort.pairwise, ?_⟩
      intro p hp q hq
      exact ((memSmall p).mp hp).2.trans_le ((memLarge q).mp hq).2
    · intro p
      rw [Finset.mem_sort, List.mem_append, memSmall, memLarge]
      constructor
      · intro hp
        by_cases hlt : p < next
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, Nat.le_of_not_gt hlt⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let xs : Coordinates := ss.map (fun s => (s.prime, n.factorization s.prime))
  let ys : Coordinates := tailPrimes.sort.map (fun p => (p, n.factorization p))
  have hcoords : primeCoordinates n = xs ++ ys := by
    simp only [primeCoordinates, hsort, List.map_append, List.map_map, Function.comp_def, xs, ys]
  have hvalid : PrimeCoordinates (xs ++ ys) := by
    rw [← hcoords]
    exact ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have hslots : List.Forall₂ Slot.Fits ss xs := by
    change List.Forall₂ Slot.Fits ss (ss.map fun s => (s.prime, n.factorization s.prime))
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact hfits
  have htail : TailFits next ys := by
    apply tailFits_of_sorted hnext _ _ (List.pairwise_append.mp hvalid.2).2.1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ((memLarge p).mp hp).2
    · intro x hx
      have hmem : x ∈ primeCoordinates n := hcoords.symm ▸ List.mem_append_right xs hx
      exact ⟨(primeCoordinates_prime_pos hmem).1, primeCoordinates_odd ho hmem,
        (primeCoordinates_prime_pos hmem).2⟩
  have hlength : ys.length = remaining := by
    have hlen := primeCoordinates_length n
    rw [hcoords, List.length_append, hcard] at hlen
    have hxs : xs.length = ss.length := by simp [xs]
    omega
  have hnumber : number (xs ++ ys) = n := by
    rw [← hcoords]
    exact primeCoordinates_prod ho.pos.ne'
  by_contra hno
  exact root xs ys ⟨hslots, htail, hlength⟩ hvalid (hnumber.symm ▸ hn)
    (hnumber.symm ▸ ⟨ha, hno⟩) (hnumber.symm ▸ hproper)

end OddWeirdSubproblems

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1
-- Credit: @willdannemann-code
-- Certificate generated with a replay generator for the OddWeirdSubproblems interpreter
-- (library reused from the accepted proof Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H4).

namespace OddWeirdSubproblems

def closesDef (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

def tupleSlot (t : ℕ × ℕ × Bool) : Slot := ⟨t.1, t.2.1, t.2.2⟩

theorem tailFits_iff_foldr (ys : Coordinates) (p : ℕ) :
    TailFits p ys ↔ ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) p := by
  induction ys generalizing p with
  | nil => simp [TailFits]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [TailFits, List.foldr_cons]
    rw [ih]

theorem forall₂_tupleSlot (slots : List (ℕ × ℕ × Bool)) (xs : Coordinates) :
    List.Forall₂ Slot.Fits (slots.map tupleSlot) xs ↔ List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs := by
  rw [List.forall₂_map_left_iff]
  rfl

theorem closes_of_closedBelow {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ}
    (h : (⟨slots.map tupleSlot, next, remaining⟩ : Box).ClosedBelow bound) :
    closesDef slots next remaining bound := by
  intro xs ys ⟨hf, ht, hl⟩ hv n hlt hw hp
  exact h xs ys ⟨(forall₂_tupleSlot slots xs).mpr hf, (tailFits_iff_foldr ys next).mpr ht, hl⟩ hv hlt hw hp

theorem closedBelow_of_closes {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ}
    (h : closesDef slots next remaining bound) :
    (⟨slots.map tupleSlot, next, remaining⟩ : Box).ClosedBelow bound := by
  intro xs ys ⟨hf, ht, hl⟩ hv hlt hw hp
  exact h xs ys ⟨(forall₂_tupleSlot slots xs).mp hf, (tailFits_iff_foldr ys next).mp ht, hl⟩ hv hlt hw hp

end OddWeirdSubproblems

open OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h
  obtain ⟨c1, c2, c3⟩ := h
  have hc1 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩],33,8⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 3, false), (7, 1, false)]) c1
  have hc2 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨31,1,false⟩],39,7⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 3, false), (7, 1, false), (31, 1, false)]) c2
  have hc3 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩,⟨31,1,false⟩,⟨37,1,false⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) := closedBelow_of_closes (slots := [(3, 3, false), (7, 1, false), (31, 1, false), (37, 1, false), (43, 1, false)]) c3
  have blk0 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨41,2,false⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 409 0x7cab994aab36ef3cbb8b70780c1b7afb924fbeebdbd06b6c9dab4bf050ac5a6bcced891e1a7168fa8eeb3e78e902ffec2faafa79d73f2e2f4e8c402bbd18ad3ef070400890000001fa1e5acee84b5cd41cd99f59bacf1018ea9d4b6d9d302d7ddaef5c707a88eced915e2c99b07040089000014b9dede8ffb09aaf9e0dedf0e9d8dc8a691038ea8caf4f50880bcb2bca7050bcdefa098b8d197c218adf1ebb5b1cbef34ec9e8389c2a87fd0a1efa38002dbcaa0a9c4070400890d88a2c89b04adb69889022495ef98fbbbd7d54bf391998dc8dc01a4d4f3b4a687038dd6daac900704008900000000000057a090e2b5e901a29e9c98e7a3020ec1efaec1dcad9cd31ebabdcedbdf95b24289dcb9fb8da9019fca999fa6ea070400890bffc293f48317ffb7a181c704bfe2b8a8a910bfd7c5b5ed16bfd28bfccf0527c3d0be9ba0c9c052f8f6c3cc89c501b3f9aaaeecca03b2cbd5b4da07040089000010d3a194910da1c786db022eafacb88bc1f8e961a6bfefb3b8bd01d38bf7859af7070400890407070000000000000000000000000000000000039600
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk1 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨41,2,false⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x1be93bcfffd02a590aed2b90af2a1c493d70bd99eb5e69303f38a91f7b10506b988abd5bfc9bf8f0dfdfcb3acbbe99221e2f9dcceb4d25bfd92a7e5ea0291e5d1a6840704008900148fe7ebc486bef52bd499d7f7b79f69b88489bfe3029f9393a1fd06d6e2d787070400890000040701f888a4819104e0838af5db02169a9a9dc7c6f796309691edd7fdcf74abe7c0b9ee02bcecb58ee507040089000005e7c4b8c90cbce7a7950fe7b8debb16bcdbcd8719e7ad84ad054582c2defcc7bf0195deb5d6dca202e9d0daffa20704008911cbe8adab07f9f690cf1ecdd2e2a114fbe0c5c52bcfbd9797055991dda8ed899501bb85dcffd89c0395e5afdcc7070400891fd1afd9c526e7c28ce12ab2cba6af31c8ddd9cb3593e6f39905709eefc494e98c01d6b7948fcc8203c1fa84b9ec07040089000000000000000000000000000027c8d088d3a7018097cd9ef18d020ccba383a7a5a1f8e01ab584a08fa6a9e539a78fddc689aa018ab381e1f6ba07040089040700000ef6e581cb0bd1baab99026184da90b59fa401cbcf8efac9f203b9dfdb83ae070400890084000000000000000000000000000003aa00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk2 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk1 (.nil))
      400 737 0x4070c94b1d48dc352d9cc9d8707c2b3eb84e908d1a285f4ad02f0b681fc8f0507849fdfc9c68aa2dc0ee185e1ddbd82ce2082a299b9b8b24da9d9ebacbd01d2cbb8e09a070400890000000000000d98cc97b8950a94d18cc6f101fb9b9efe9f0ca690e4acfb048cdaf6e4a90505a0fdf6c8aac8b2c00bb48496f5efefb81bc68ef69382854b83859eaea401dfa9e5f58e070400890010b2ada0b9d0d19d23c8ae8dff999755f2b0c8b7fb01e9f691f0e505b8aa8bbf070400890000038cd1d9b08904a5f5e6d083020897b98883fea2f7f61195f5d1f3b0eae925a0aef9a3c58059fc878f94c801f582effdd407040089040702d2feafa5ed04c383c58ccf0219bbd9b3afe59aaa35b882f8b1f5f073f7afcce3c80297febde9d507040089000000000000000000000000000000000035e0a69dceacf974cedffae8eb0299d1c18dff05ff81b1a111eb98f337d7fb0704008900000001c3f0d3a8b0a503a8faf3d5af0882a8e9b315eb8aad41809707040089000012fbac9df9ad0a8a96aee0a905d1cbb793e710c9ab9eeae30c90e0a79ea1050b84bd93dbd3e6c4841793f1d19ee08dd2329e90c88ed2ce79a9af9fd68302cab4dfff86070400890020eccac58ca4ecaf44f6ddbafaa7be0195c4eba6fa8d02e992f789be07d7c6cf8f07040089000041b4a7e5fecf010de7f585fcfafabea11cfddcb6c0fbdb983ef09afacbedfb0197ed9886a1b4070400890407000005bcbe93d3016abcefb6d3b3ae01dfb6a4c8db8103e4dbdec2c807040089000000000000000000000000000f8a9890a4aecbe6891fd29dd2b7a98e9a44d2f8dc879a9b01a5e5a5fba78a0704008906b7d5ddc4c50882aaa9ec97022988d79ab7b289f25696b4f29c8cd801bafab1d58b8003c3c292c1ad0704008900000407000001a6ffacedaca2f501ded1f3b3e9b6a70216bf80b6badb9ec5e72f9997fce282ccd066b2a6ffbefadd0704008904070407070004070700000000000000000000000000000000000000000005de00
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk3 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨31,2,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 466 0x40703afdc9c809d018ff489aadf0205f3f6eea5d4f6ca8a0cb29afec2b8c08d1af1a2d7f3f8ac40f6ff9f95c401b0ea99969807040089000000000000040700002a8c98e0db8f0105b1e9d8b2ffb2ae830bd8c98bdb8defae1c9eae8de5d8fe4cf3aecbd8fe0704008903c8f994e8c502d5e2e0f6970210838ffeb292ce9a22e1f2faabda9b53faf69de78a01e4d49bef890704008900000cb2bec89908b7fcdbf30216d1dfa197c5a09a2fc0c1cbf6d2a76787cfb1ded001f8f380f888070400890000000000000407050004070500040704070018ebba9ccab3f7eb348fd2a6fee0aa718a89abaf9102918ca09bb207040089000000000000000042b2e79ac29b0109fbece3c4b397fdd514f598dbacf3e6dc2db092f3dfa0876dcb9cdffe90070400890407000004b3afcb93011febb6b5bdbada9342e7db8dccc0af0190f8eeeff8ad070400890407070000000000000000000000000000000000000000005edff1a8cb0108b1c6edcaf2a293f211ccd9f6de99ded826979c85f7e1805c9b8c97ffad01fb90cce1fc0704008907e0def2d70cc79ff09d021a8d9fa3ba82b4b936e391af8edd9076eaccddc4e3029eff8496fc070400890000000000000000040704000407040000000000000003cf00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk4 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨37,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 566 0x2b6b7d6d6a2adbb9d058bb3e484e1a2be0b859bddaf9ac71ad586cbe186070400890003b8a9f5caef84c39406c99cc094e1bffe0de5989190a4d41df5c7f18bb4070400890004cbc295d694cfb78708a397defaf0f2a50fe7c2afd7d3e621968996b5e30704008900000000000000000000000004073e8edef7dd01079b86e590cbb6e80f90f2fc89d0ca20ea8ae3fae64fa4b782a107040089000000049ec2fbcf82e696c1088cbb94a4abc6fb10feefc5ebddb724eeaedf8ec507040089000a9da388b2a3c8eb13c5a6aae3efea2980d0b898ed58faedb6cc07040089000040cdd4a0accb3b9293bc80f90206a5dab98a9982b7f70bacc5a7e78ebab515d780cc85f9962dbefaf9e6d3070400891894ed98bd010e8fe8f380d1a78a19bb95b9d9bde430d2bc8af1ca0704008900000000000000000000000000000000000004070407000b9198e2a5aee48215a2e0fed2ecb52cd1a9f8fbb660eb8286af0704008900000084000000000000000000000000040704000407040004070407000bde8d8785d4e6a616b5d7fe96a3e92f85d1e797c96687f2c7f301f6bec4f10704008900000000000000002ddae4b48d0104dae1b2dd97e2bed808ffc5c4a0eac5cf12f0ad97cfb1a728faa0f8d5ad62f4c5f383070400890407000000069de499f4bdbfda8d0bf48fd5e695fbc218fe94a5acb6b2369ab0aea7f007040089040700000024a9d7e4ecc9c145b2fdd7cbc10191cfd9c8be02bbf6d5df0704008900000000000000000000000000000000000004b300
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk5 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 428 0x493b9da9ef3aa89b807f7a7c792f5958710d2be82b4a3f5248e88dc80c1070400890005c58db3c3f9c0f4f009feb1b3b7e5efc2138aa588bcdf962884e6fad9cb0704008900000000000000000004d7dd87a1908badae08f9dfd0dded889c12e498b3f38cd028dfefc384ba07040089000ba7a9e5fda3c5d815cd85abf394852daa8781f1c562abc18eeb07040089000024e4a5eca5f90ca1b7a48cd30206fad5c7f18ebec0e30cc5db93cfc3cadd17fbd0c486ded032a4ff829ad0070400893fc2df9ee3010f8b91f89decc3d31b99befecf86a133fb9adcf0da6d84d1a19c070400890000000000000000000000000005a3d4f0dbe88db0b50a8ae8ecadbf9f981594cda8ced6b82df4a5c8f6c20704008904070000001ee1fac782dce13ae3a1c4e8b97baac296cc028bc8dbb30704008900000008dd84a8c6d0c7bbaa0fdde7aabae9c8ec1e87a382e4f5c33f88fbecd5e10704008960f8b9c7b70112f7afb7d1d3e88e2290f2ae9c9cb4419ac5bbd2bc0188ea87a2e9070400890000002986aaaefb89b44a80ccb0cdc6018db0f3acff02a8d5e9c70704008900000000000000000000000003a900
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk6 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 468 0x1cbc8efec6c11dd6b3eaa0eb02029fa6b399c6eadd9204daedfa8fece1ff0a9bf2f18ac2d818d6d989edf0070400890fe18ec6930106acdf84d0ed84ee0da9b6d1888ac11cf3f4add988070400891ef5dfe1dd0107ffb8999aa3ea9c0fa39d849ba3f52086e2d8c9fc0704008930e9a6ad9b0109ce9aa6d0bed5b011a9eaf4c1e4a6218d87bc9aa3070400893381bb9be5010bbbe8c399a08587148ddaac979de8249ff5e78b96070400891eab99c899010dbfdedae0f99bc415efb091b780a526acbfaeabe4070400892cc7e0b2f7010fe294b3ecc4adab18a8abe78bcf9127b2e491fc8a07040089000000000000000000000000000000000000000000000003cbbabfe0f1bcf68306ede2b19ac3e3910eb1f082c4a1851f9bf7aedbcf070400890008d4e8a2dbbbddc910c6aac6928af222dd839fe2df4babb8f8f80704008900001fc389ddf38949ec91f6d9830205aaae8e92affc8e9d09ce95eacffff8f712ae96cdcea9ee26c3c2a993c1070400893487ffd193010bc7beeeb2e9a9f614eba099faa2e427e7d2c4d8ab53c4c089e407040089000015eca3a4b5990106e7edac85fec29a910bf8ddc4bbcca6f015c482e298c1b229919e8fd388070400890407060000000000000000000000000003d100
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk7 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨31,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk5 (.cons blk6 (.nil)))
      400 753 0x286f2d98b99b2bcef04a7d3a5fa8fc1fe09ace6ce80a1cd16cab1e382fe0704008902c6b296a30102e6aca7eeaeb0ffd605accd81d2ebdbd10b9cc5a2f7a38218acc897dbd33ae6e5f0e207040089000000000000000059d0d38aeb1df09bd8f90203aaa0c5fc8d88c39e06aeab89bf9ed8e90dace2e3d4b7fa1cfb959bbbbb45f993ebaa0704008904070009b781e887e2a1e21281f8808eebb725e6d89183e65281bf9a8507040089000016e3b9f0f8ed0105e6e4d4f2d597c98c0abb8de8b089ac9e13fea5edcebbe929f89d89d6fa07040089000ccac0d09ce4988416d7b9829ad39a2baaf0dff5dc5af7add1ce0704008900000007b587bfd6d0ace3f00d808d92dca3d79d17b889a3c6e7f72ce3bdd58eee07040089040706000000000000000000000000000005d2a390d2fdc7cb9f0a9690baedf7ff9913b7d383c6c8c328e3fdfaee9f58bcdb83fd07040089000dcf85aef2abfaac18c6b1ab89d0fe2ef3aebf988962b59ca89a01d5c1c89b07040089000000000000000000000000040704000407040037a5beced70103abbdb3c3bfeaa8f506b0d6decfa3fcd80db1d7cadf81f81d85e9b3c1824692f2bdc007040089000582bccaf4f7df9af80986a1c0dfb7b6ae11a4e69c95ebd924a39ff7fbaf4ed9bee3cf0704008900000000000000003b8babbaf30103d3d791d887e7c9b306fdbdb2fe9ab0e00ed2ebed8af69a1fe3baa0dd824cdfa4ebf5070400890009f8bbb0f982ddd412fefcf4b7b8d927ed889a8ba956badbc7d701d0e794c90704008900000407000ef8b6e0d3e2c0f11af7e0f4c7d99333bae1a1c6806bfdb2f4ba01eaa1b3e2070400890000000000000000000000000007cfd3dde2f7b3f7ca0ddef6c0befd90801aa0aaff83e3bd378b999585dd77c1c1b8b3070400890012b4a1d7ca909fb02197f4cec8abce3fb3b4e0ccfc01858587f0b002a0d0b3da070400890000002cb6a4d2f7b5ee508baad180d4019980d1b99c02c187d0c905b8c4c20704008900000000000000000000000000840000000005ee00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk8 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 433 0x3cceec1c5f7fcc1fe06f0baa5abe982eb0eb7c1d4d3c7aa1fa894faf4910704008903c293dbf10104d1a38eecaeffaf8208adc8a9988cce900ffbacc785f5d221bfd799a3b848d68ba3a00704008900000000040700000004c9f5ffd8d2d9eddd08dfafe0ec9c8b9012aceccda8aa8b27e7e7a3b2c60704008904070000001ad6f7898e9e8c32fc85ef82a66af9e6c59c01e883f48c0704008900000007c8d7eba8bfc4f5ec0dd2aecabe98b48a1a88ab928fd2ef36d8eba88ffe0704008927c6c1e3b90110b5c4c2de97bfba1dccd7bce8f2b438c68abaf0ba76d48dc7840704008900000023ccc5ace6ffcf4096ce93bd9d7acdcae68e0281a2e6ab0704008900000014fd91f2c78af3ee24e498aec8858442a880d3f8e67ed7f1fc810704008904070600040706000000000000000000000000000006ce9d949f8ecfaad90bf5cc80b88bf7c316e2c8cda0d3f02fe3e88b83b567d49a9c9a07040089000ffbd8b7a59aeeeb1ce4b3a0fce2ed36feedb1cfdf73b2878deb01faabc1a10704008900000026c3fde4b6edda45bbbb8db2940184dad695da0296bc95a404dc91d407040089000000000000000003ae00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk9 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 447 0x49a9fcfd6f2aa8fb00884a5beb799bbb210edddacfc9c9824c996bac1c007040089000a93f38fb3cea99f13b3b1f3b2ebc528db868ba9c958a9a9b4db0704008900000018c1899cd8d59a2ee99b96ab9f629ff5efee01d593ad9d07040089000028c18ec7afdf0106f9effdc1cebed0fb0cc4a482dd86a59117f8f2d5b9b48a329fa0f093d70704008901a8c59698e5389787b2f7020f8ac79cf7cac0841b98b8a5dee5e633f999b38b816d80b5a5f207040089000049fd86cf011090f782c4d087a41d8ad8afebbf9237c880dbb2c707040089040707000ae4dda0cffe85010b88ac8ebfa9afbac313b3ba87f0e4cc9222fd9b93cef880070400890407000045d2b58eeb0129c68885899df648ece9a398f30704008921efb3c6c5012e98d6c5d7a6fc4aec848fd7f6070400892cab8eccc30134b4c1f39cd59250e9d4d595820704008900000000000000000000000021edfdd6c0f7011aaefaaebbbfc5892adca49df5bb924af49cbbbcaf07040089040707000407070000000000000000000000000010b9dfceb50113a2d7e3dcecd48821e592f39fa5f53cf5b9c1abdf74b0cfa6e60704008904070600040706000084000000000000000003bc00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk10 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk9 (.nil))
      400 541 0x40704070005e7e3d8ecdcccbe0c98dbd7e8ab941ab9fafdb6f43ff1b58ad1070400890000040700089f849980fdb8830fdfcaf0ddc9b02185b6a7a6f547d7d9ceda07040089000017a2e1f8b7af010589a2bb82ded2aaa70992c1dde4beba9d11bc9a9e9484d024d4aed4a1cb07040089000affdfb8d5b6fcf413e9f496eb91f625f0c58efcb14fbdfe92e20704008900000006bdc9e5c4bfa7dfd30baecce4f18b88a214beb0a5d38af02791f58cd9f2070400890407060004071894cba69d0111c6a5b3babe999e1cb7c7f8d1e6ab31edd9a9b9ba59f1849898070400890000000000000000000000000000000000000000000002fbb984c0d30102aabbb2fcfbfcea9804f2a4c0fff7c6f60acedc9c99f1fa19d1b88a92ff070400890407000074eddf8b0107b8d9b493d2f19b0fcf8db8fd94d721f185a780a5070400890407070053b0dfab010ab7a8e6c689e7fa13f787a1c381bf29e984dfc38e070400890407070052fbabdb010cfbb99fddd8bfcb17afd6fddbb1c12cd3b9a3e09a070400890407070007b58bbf9dc7890108f29ebed7ece5e3a60fcbe8a7e3d7a7f01c8e8bb0a3bde6070400890407000019ef89bad10120b8b8d1e499b038f0ffaefb8366c6a6c2c907040089000061aed6a3011598a4f1aba890b622aacbfbd880933c99cbaba4e20704008904070700040704070700040707000084000000000000000000000000000000000000000000000000000000000000049a00
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk11 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨41,2,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 507 0x4072c9e93c09d0105c0d3b4d093fff60bc6cec0a1f3ac1987ebb2bcbc070400892afa93d5f30106f7abc38d83f6cd0d9f9bdfdbe19e1be596c6dffb070400891ca9888a950108aacedbbbc7c0f90f82f4d5c98fa31cd9cfcdc1900704008901d9fcfceb0109f8d2b4fdcbbc8611b7be8c9eebdc1fb6fae1e4ce070400892ddc9786f7010bda82828ae68ac012fb958bbd9eee219fecefa6f807040089138ed9cff9010dd5e9dad1808d88158ac3b3ef84dc2294a5f6888d070400891488b7a1af0110d0e9f29fe58fb817f5d7c9daa6f924f1d18aabcb07040089000000000000000000000000000000000000000000000000000000038eb5dcffddecfabd05f994bf859cafcf0cbd988ee38b9b1b898b8cc3b1070400890007c1c1fad981f7a40eacf6af96fa8a1e8ec3f5f19441aaafc7a407040089000019b79dbcaa873f96d6c0c7ad0204cfdca481f892f5f608aae1edfff1ebfc0ff5ffddce8ef621b4ba98aeac0704008919dee7859d010a82fc9bd3f184e11288fafdc9da9322c2e59beca248b89bde8507040089000009c1b7e2bdf70105f4868ecd83e2abc20aadd68f8ac99eac12d5f9809387ca23d5eee7b9af070400890407060004074496a9f3a516dce3a6b7020fff9a899b96b29419f4febfc4aada2db88bb2848451f5abfcb20704008900000000000000000000000000000000000003f800
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk12 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk8 (.cons blk10 (.cons blk11 (.nil))))
      400 435 0x40701f893e6e0eb0101b989efcdb1b2dda00384adf2caa0a79e06cac5998fddf20ff2e8a9ad9707040089000286c3c7f48ceaf2bd03f5c5ecdbf2a7ee089cb69ef18b8b11eb9cdd84bc07040089099ec8f99b9f0102dea5e1d6db998ff204f7c2a3bce3c18809b6bdd4fbe0b713e3d190dbe007040089040702a9fd88c3f725c3aaf3ebfd0204aefa9686fbb4848c0789d2f4dfc4dadd0cb3fe8bea92dc16aeecaafae60704008900000000000000000000000000000000000000029de4849292c6d1c604a1fc9eeba1c48308f9d2abdcf0a213b5bba8cff9070400890002fda8f3859c8a95d005afb9c0fce58cee0aa1aafff9eef815c3ed8ecb9a0704008904070000000000000000000000039ce0ad95a5bcb7b005e88f87c1b6f7da0b8dccc3ebe6fd17a7839af99e32c7d2f2e707040089000000000000000000000000000004070000039faf90f7a70101a1ace4c9c9deba8002de8685cb81cced06cdb2e9a1ebd411feade89adf0704008938a4dff08d69e1da95af0203dfe296ccd997900890ecede391d813d1e0a1a28b35bdfba1ac0704008900000000000004070500040705000000000000000000000003b000
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk13 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨31,2,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 435 0x1bddca0f7869e92ab038e8d90d1f88cea06dfd787f2ecd110a5ef9f92f20704008900028d8eae9eeeb49fb404828ffcd1f1bfba08b6e8eebac28412a4becf8bf4070400890002e789fd8c8b95fbd10587ad83e3a7fca309d4ddd5c5afd214a38dff84f50704008904070000000000000000000000000000000299beccf7b7c4cf800499e2cab0cbc3fe08e8b7e3b5d998139090efc6f02e98bc88c3070400890003a788a2bfd9f88deb05fadad09ca7c6b90bb18ec982c08417f1c6b8d98f33e9aa97920704008900000000000000000000040704000002a6f99fb3c6f2da9404b3bdcd97fdf1fb099eb1c3c59af9148596ebbd8d30b392f7b20183e7f28c070400890002dfa2f1e0c29dfdf6059f8ba080fec4d20b8097cdd3f4b717ef85d3eeac070400890003d4d9b2aec2c3c6d706ccfd8da398b1c90ccea4bfc8faf41abbad8de4c4070400890000000000000000000796a7bffaeda1c80ddab0dbcffad51ce1a9afbcd53eb2ccde9b0196d8b1fd0704008900000407000ae494be96d8dbc513b896c19ca59f2591c3ebb4844df6cfb38e01a987ed9e0704008900000000000000000000000000840000000003b000
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk14 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨31,2,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 590 0x9e4e1b9a2b30174b89189c8a5d3dc01fcceb287ddf6c104e28acdb6f3d80cfdc0a4c99b070400890001a4c1d1b8e2d8fa8802d99ac1fdb5f5ad05ecf6a2d5c3820e90dcb6dfb2070400890001e9ae8ebdc4c6f8b003bde9a59be2beef07a7bfc7e6aaf80fedc6d280d5070400890002b7b0c0e9ca8aedc204b1adfdf0e8dbd008b0b9a4899a9211cab0eda1f807040089040708a2ccef9ebb0103f0eea9b2ecc7cbb306a585b1a094acd20b83caa8e2bc9513f0e991cea7070400890000000000000000000000000000000000000000040705000001acd0edeff3c5d28602ea9f96e8dbafb90691f199d1e8f00ee9fe88e4f828b0fdbba4070400890407000498e0a0a4ffd9aa08e6a6a6b0a0f0138bbfc8b4c82e8da396d507040089000004070005f9afcefaaedeff0baec7eedcb38417ec98f2e9d933dddaf2c60704008900000dd794a4d59b0103d4c6bdf5fef1efc306ccdb81d4dbdfa10ccde3af8edefc1abaa4b8f2e7070400890007f7f4dd829494c80ea7c0b4a7f9821baafeefb3b539ae92ceb60704008900000004d6d5f6e9b3d6d5bf0899dce7929effae0ee4bb92a4bf841c9fb9cb86ce0704008904070600040731f0aef1c1010cd587d6f1c48a9214c2c3c3ef84f723fdb5c493a640eedcf3cc0704008900000000000000000000000000000000000000000000040700069cbbe8cbbd9efb0bf1cdfda78fd818f8f1a29bbd368ef7f3b20182d99aa207040089000004070009ad88bee1ffccba10ee8bd9dbf880209af5f096df43cbb080a80192d18ae507040089000000000000000000000000000004cb00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk15 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk4 (.cons blk7 (.cons blk12 (.cons blk13 (.cons blk14 (.nil))))))
      400 515 0x33010085040704070001e7becfaab8e0d1fd03ba9fe093f9e6b0079fffbd96fdb00fdda3dfecaa070400890002b4efd6ba89c492e204acebcaddf0ddf408a7e8a3e5839b11b8a294c5990704008900000000000000000002cea3fcd5cba0ebd204dad2f0fdba93b808ffa9e79093a512eff380a1e528f9a2dbcb0704008900000000000000000000000000000000000000000407000000000000000000000000000000000000000004070003858f9ea5f883d4d205e7b28fece3b2eb0c97f3d5dbeded1ab899a8cdd90704008900000000000000000000000000000005cd8bfdf4a0b2c00be0dca5c9fcc419c0bdb0fdd63dcc83abaa01a7dfb1ec03f3aade0c96e6070400890000000000000003ca87b192d2f9cfff06eb8c998ece9de50eaca1fe9288e91f8fe1cc9ebb4b9594e18f01ccdaa89104e1adc307040089000492ecfab0f9b2d8ab07f694f796e9eaaa10d08aacb8a5ad2488ed9d948c578e91baa407040089000000005ca2cbf1ff1ee0eed0d50204c48ffe82a7a0bbfe08d4a696faedb0cc1295ce8281e5ba27b5b1f7ad865f998bf4db070400890407000cebafdcc2fba6a218c3c9fd96edb433bbfbe0f3866fd4c4f2da070400890000000000000000000000000000000000000022eab0b4dcf7df42c5bfeabb85018bd0e4af8902aef6ed9b05dbccef0fc8b12ea307040089000000000000000000000000048000
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk16 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨37,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 686 0xee3c0a5a1b086a4df1f8186f3fabf86eb43a2ea8cf69ca101a2bbfbb4f99d03babbe8cee30aa58eabb90704008903ccbdcbc5bf0199bf9997950210a8c9abec94a7d5a2229eca94d4a29ccf4aa3fc81b6e8c801b3b2d291f8a003e8c8c798a40704008933d7ccf38709aecf8bfb4a87dc94b51fdedeada90aca9fb9e30532dfd296cfa5e3be6abe99c6c5eed801e782cd90afb004adf7e5df83070400890047fdd481f1f484890189c29ae39181f402a0c7e49fe0bf04f283ef97a207040089098f9fbcf1ef03858abefba5026085d1e3b9aee1b001ad939784b4f8a602cae5ccbdf6a305b68ff8cfc2070400890000000000000000000000000000004eadc389a4e4fd880195d8f0edb8f4b702ba8eb8acffe005a9bbc4828d0704008903fdf69bd7eb0168c68fd59e92f4aa01bcbdc28d85d6a802e88ac4fca1da05f3cac9b0e0070400890000000000000000000000000000000000018febaa92acdeef02ade9cdf8abbb058ee7a4e0910cadb5e9cd21d2ecb36494a90704008900000055fce0d1ab8e88ae01a4a0819bb1f0df02d8d3fa93d9f105ebdd9899a5070400890072dba2c7b2f090f601cee79fd3d2daa4038b8bf7d98ed006bd8694ac9b07040089000000000000000000000000005aa1addff7fcb6b401acb88afdfc908002e9eb9992e98b069180b6c78e0ee7eddacd0704008901ecba92d6c70169f6ec82bdeadaf401caafbba1b3a1de03a8d2e7af80ba0799a2a5d6d8070400890001ffd1ccb59bbca303e8b0f3b5f3b70880e6cec2ec11afa69b8907040089000009a1eac5c3e703fc9bb08ae301a9b3e5aea103019da8a2c6b1de88e6029bce80fef2f3b4049de98bb98f8008f0f7e5d48b0704008906dfa6f2a50102e0ff83eedce1d704fcb0ddc0b3e109bfe2ea84c00704008900000000000000000000000000000000000000000000000005ab00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk17 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 417 0x4fc986a5bae2b3f201988280c7c893e302befdf4cacffb05b48492cfad0704008970c9e19dc5059cf4a7df97026a95ef8eeccaa7f101bfb485cf86ba9302edd686f4d18005ffa7fddbba070400890407000000000000000000000059daff8fafc594e601abb1d4a581848402e7d18fa5e4d8068c9cbb9bd2070400890001d8c087a388c0e7039dceb7f6c9bb06e3f4a9e7f60edaf5ee9107040089000006d383ade5d1029bd6b9f79b0201859de987a19ea2c401f098f5a4c390ce03caf0c79dd49a07c2f2bdab9f0704008906e0889d870102aaf39ceec8b09b049aeeb0b78d990885bbf997820704008909c6e4cff90102e4d08dfdf6fed504f1a8c2cd83b108e7aab3c88707040089000000000000000003d5e399d4e10101aa9dd9b588cbb19802aabecc8ff380c9049a8fbfa9a3fb088486d6caf80704008904070600000000000000000000000000000186a7b7d0dbf7849e01f2918191c2c9f003cecac390a3b207cad584bb9e07040089000000000002b8d4beabd9d2e404b3d5ce91beae08b4ee87f3ba11d3d1fbbf26a6a2c4070400890000000000000000039e00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk18 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨41,2,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 564 0x2d8dfb8c88506a692e2a2d7020de991d8fde491d8921d80a590e088d7b53ef5e48aa799a40197fad2a7b0dc039debfbb280070400891de1f6c29d1fddb2b7d920db90b2b722d6cca7f323d4aaa2d1052afce5cbbcc7c6fe5a96d389b1b7d401c3d1d6f894b403d8be82a291070400891fa9acb5dea10119a199c49793cac2c530a0edf4f1818ea765a1a3beda9fd301dbd7b0e5a9d907040089003cfadfb5d2e1a8c374badeb4e8cef001f4afdb8c9ab504929588f19a07040089000006cd8ae2d09509ddd8ecf0870251aba8c2b4b4eab40192d1d9a2fef8b6029892c3b1d3f104cbec8fc0a2070400890064c2fabb8fcef68401b0a19ecf8f8dea02bde1e4a2bbd004df8991dacf070400890bb5bdf385b107f3e5f783dd0692f9f982f302d1a1fd819f70b5ff80b5050181e4fe8cd8bed2de01d2a59ef982b4eb02f0ddadbf93fa0598e098a9d807040089000000000000000000000000000000000000000006b4dba89ed114859484b3fd0caf869ac6d319ffbef6dbff12a9b18ceed50517b7f6958ed6a2fdcc2ce39993a9b48da35dfa8f80d6f1bc01cbeac7cdb3e103eca394e3f8070400890042adefe6f98c88947ee38cfff2e79d028a82a7eeffc404c18feeadbf0704008903d1c0ac98a90158c5b3bad08196aa019fd0869dfcb4c402b0faaea693ea04fff495cdf4070400890407000000000000000000000000005febc2eb88b6e1ae01ace48ca9cad7ec02ca8bd2e2c68305b4d398d99c0bded9af81070400890000000000000000000004b100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk19 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨31,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk17 (.cons blk18 (.nil)))
      400 430 0xcc2d9feb9dfc185bd1aa386a2c2cedaa139808dcd87ebe30189d4e4bcc39702f6f4c2d38908dc81c6ab0704008900000079f0af9be4f5ed01ffdf99d1b29104aaeaded5b30abbfcfaa71cc1a5f954eefb07040089000043f59ac49b3afb88fdff36be809af12dc3eed4d52986e5f1c70516b9b581ea9e90e8942af1c0fde1f0fbdc59fefbe290c58901c39ea6c5da8203d7c1f7d3db0a849094df070400890048e7f4f8a9d3c2c4018b8d9ad0ee928b02a3f1dfe09dc904f99fffbafd07040089006193c3aaffc5f8f401af92fcffff979e02cecea4a6998a05be91b0f1cf07040089040700000000000000000000006993e0fc8182d0c301bdc9bd9ed4e2b102ea95f6f3f28a05f7fbd3de8c0cf0dedab8070400890000000000000000000000000000007d8a93e8c0cda28b01e1bfb0ac96dca903aee5fceba9b20787fbe097d40fa992fe90070400890000000000018d82aad3bb9bb4a201fe9db98885e5cc03e5d8ddddd9a607fb94b5ffa211a387b690070400890002d4a8a08e8ce5fc04e5c39483e4be09948dd683a7139bc0ae8f29d7efa9070400890000000000000000000000000000000003ab00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk20 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 514 0x42a891cacacdedfa7ed892a7a9a3fc0289eba8c1dcee04c0ddfce3920af0ef849d07040089004de5ceb8ffa2b2d50194cfbff2ceebd702b7ee94e1e8c305a4ca8ed6a9070400890001bbdef4aaf1e5a602e6d5e5f2b58405f0cfa7d2d20ce0e6d1ce0704008900000abeb6b180bf0e98a2c380950273c4d5e693e6eaa401d0a5a1f1edcefa038df6fa87aefc06c2fff3c3ee070400890407040707000adab39b970102b59c8dc4c0fbbd049e98ddefadbc07d1bce8aa86070400890599ff99d30102ebfcef9e8bafd004cddde1cca5e7088a86ccb8c80704008900000000000000000000000002bf9c84c3af010193cfcda5c1b7d9900282ec82a29b889603d2d2fb89b2c406fbc0f0edcb0704008904070600040703bcd796cb0ea6c2b29902039bcfb2caad92e1059af6f5ccdcc40991b4baf4f707040089000000000000000000000000000000000000000000000074bca6da99c6bc9d01d1fcf8a0e7e0ab039192feca92c906c9e0c0959d07040089040700000000000000028f96ebd88cf68403e8f1a5a6859a07a5fed2dbdc0fa7ecafce219befb20704008900000001b1d294bb94aec5e602b7bdd39caadc8904b1c5d6f7cb9308b0e6c6c7e0070400890000049283ffa8d30101b7d485ddecade0ab02c283caf6fbaeec04c4c7aedfbdf208d58ffdcda40704008904070600000000000000000000000000000003ff00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk21 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],53,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 448 0x15a9a49b9d0147bba4e4a4b5b1890188c3b58a8ca193029ebddcbf93af04edc2d3c1ad070400890001acbbaf95d9d09c02c9bdeba7c5f505b3aff693fc0bdbf793e707040089000011bc93e4c59f05a7b9b992b32babaff4b8fd1f96d5c98691198ca8b3acdb056a91a9c6d09bd59601bfabed94fafdc402edc6b3f2c6cb05ff8792d58407040089058abeb9d50ca9c0e8c70201ee87cfd18fd89503ad96e0d8c7bf06b3f5fdc086070400890493a7cdab16d2bac4b902029c8595cab9e49003f285c7948a8a0781f0e3b7fc070400890bc6e1e9b703ecf5f8bd0202ceabafe9fad2ee049ddbabbbf0e407b5eda7b2ca0704008909f6bfb5b903a7bfe793020386c4f9cddd97fe04daa3b2a4cbe607cfebc9aff10704008900000000000000000000000000000aea93fab7e303ce86d3bda1020187ce8fe888bb81b201ede494dba5d0cf03acd6e9ecd9b506b2fbeccdd80704008900029cb3abd9a8b5cf03f2d6c28ce9f0078382ddf6ce0db5c4a29807040089000004070fb2a7a2ab4db0f6a1cf6cb09de1a13df7f8e0c55cf7a0a0970502fa8ddfacf1eec404e4d0ccdc96b308b299ccd4b40704008900000000000000000000000000000000000003bd00
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk22 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk21 (.nil))
      400 583 0xd91d09fb6aaeef7df1bc8d4b9c5f9b6ae3be7b2efea98dd0190b8c0f3c1ce0389afd6f0ff0704008909f09bfddf12c4dee9f50228f1eaf5b498fcac55e6bcd6f1dc9a01ba92b199e5a603c1c6fbd3fb0704008908e18cdecd129584b4ef023a809693f783e9d96ee7bfabe79ca201e8c28b9aefcf03f8b8ccb1c8070400890394dff7f5c3014db2a5a186dfbfa6018bc39da7e0f2b4028ac78ff0a09b04afaa9d8f940704008904070398a6a3bdbb0994dfc1e9e9027bbfa8def497eee001c88bede188b3c902deecbb98d4e804f8c1de8bfa07040089000000000000000000000000000000000000000002a1b5c2b7e4d50386919afda1c70210b49eb5aedc888ca222b78795dff7dec84ad98985fbc2d001b4b2f1cfcebd07040089040700000cc0f0f4c10495d0a6eb027eb1b7a6ba8fcb02899a8b8fd28404bfaddfdcb9070400890ae6ddc88f14cdff988502019f93d5e1d2a2f402b08781bac59e04fe828fd2f40704008905b6fd8f990aa899dab30201bfa7c1b7f5e0f002d8f2bff1b7b20592f3caa588070400890407019c8ee4e3e73484f6f6cd0201e4a1d0cde38db603909ef4e5a6d905d1c7fa9bc30704008900000eaef9d8e315e688c8a102028cd7e8c5c7e9ad03b3abb9cbb8ae05fbaaefbfeb070400890da38cdbcd04b6aef3ef0202b9ecfb9aded3a003e481be8191f406909caa91fe0704008916f696bdfb07d287bfa90202fdeaa29de9a09004a5938ab3c2ba06cef0da88ba070400890000000000000000000000000000000000000000000000000000000000000000000004c400
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk23 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨41,2,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 404 0x7ce94fa97228b9e94cb2fa9e2e1e50baeb4dc9918ccf9a9b3051aaffcbe9892c4c2399c92b4bd87ce018a98bfe495e902f8acf79eae070400892498b2bdb31dedec8fb739f4e4c8b933ca9e9abd1198dfb3bf0525a1ecdbb0fcb6d94e98eeceb8ccb001a9d292d7dec30399d9db81dc0704008901bb8dbd8ff1ef0115f3cfb2fce2b3bddb29ec95e3a5e299d957e796cea18aed01bebfa69acc87070400890034ee86ebd9a1998a64fe98c499aaac01d3f3e7f882de03cbdcf0d6e207040089000005f0fbeeeebb08bbc4b0a4e90246c4988e8b82a8c37f9495eac2dea101f2f6e382f3fc03fde086abe707040089005795d3c2c78188800198ec8d97e29aad0293c6bfb7bbe7048eb6b89dbe0704008905a5e0cddcdf03d59bbfd3f302ecf8f8cfbd019cb3eac6d13491a3c29b0570c69c9b82e5b48601b6addcd9938dc802bfdffa9ac88204c0b9cdf2c40704008902fefd91fc9f01018b97b2c992ca9ef601d6d2ac87f7d28602dbe3b2aa82cc04e1e6b1d5f207040089000000000000000000000000000000000000000000000000039100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk24 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨31,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 454 0x19c9ffd9ef0109bef685bfa69fa2c813f5ac93f691a6a32b9ae49198948e68adae9b82de029c99bf9b9e0704008907bdd7fbeb0dbed6fbf9021dc181f0c7c9aea03df5c4ff89cc9e0186aab1f0fcf202c4b689b097070400890011ac85e786cc8cfb872191a3f6c5f4ddbd45c3dea2dc92a10196ebf3c993e3070400890029edd8dce1acbfbd4ffbcbf295d6ee01a7e5fbc9e68b02ec84a1e5bc0704008900001ca9c1ea9f0137ecf8c0cba7cef264d89de0ce8a8801c0aea5dee3b70393d2ba9ae007040089040704e6e2e39af701ccf6a188fd02598fbde3c2fffb8c0190b381a1a0b3dd01fd98c8aca3dc03c8badae1e607040089000000000000000000000000000000000000000004070407002dc8aa91ecb8aac65786ae8efef78301b6d4d8b09fa2038ca49aecf9070400890000003ce699a8a1c8a8d06dcdf0abdee1ee01d1b3accbf5f803b7b38bde9a0704008904077a88f2a193016181ecf3feecebef019d9887f9c0c8cc0293cf81d5869903f0f1ccf59b07040089000000000000000000000000000000000041e8e58ea4f28cb076d4ada2e2fada01e2d8c79aa7fd03dbd799ce9e0887fea1e70704008904070000000000000000000000000000000003c300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk25 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨31,2,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk24 (.nil))
      400 581 0x4afbac99cae95bf9e09bddec3de8985ad16f3a5c0c8cfde3eaf8ca29cef01b9d3d195b904c3ccf3fd0704008900079591f4edb7e9e3ad0f84bee2a8e4add120cf9598c78ff34ee3b5cc9ae701d6c59cedb904fed185bb0704008902a1f7b8c4a9048f9d8896e3020c9daec4acf6d3f5a717aec5e5f6a7bafb31839f8691b7b66aae8af9e4d10280efa6c380070400890012b0d6e998bfededc82191b9af9bf8c4923fa788acaddec30184eb93ceb1db02a0989998cd070400890000000000000000001480e49aa9c9c08baa2488cfd8f69bf8ec44f3e8bef385c30190cb93f5a5e102b9d78f80c5070400890000000000000000000000000000000000000407029dc3c5f7c702b6bbe0bced02068cc599e0a6a3c6ce0d9db0959496a6821ff9d4f6dc98e75781e7a5aee2028382b3bcc8070400890407050000000000000040010085040704003f01008505bee4b4b9b901eaa1bc93930212c7b2b9da8da3cba523ba88c0b1efab864ab2c080e8d2b801a1b2fdec89fc0385e5b2abc70704008904070034c5e798ef83c9f064b1a6caa0c3ef01d2d2bbfcaafd03c8feecb4d907040089000000468e9eafc5edd9d87eb2f486b29c9a01f1bcfaaeccde03fada91c6b3070400890407000000000000000000000000004bf1cd9194aaa3cf0188e7ecb4c8dac50285afbc818ae604a4b9d1ed9809a5edee9c07040089000000000000000000000052cce7e8b3fab3920194f4ebeb8cc590029cbedf9af7b004d4fba281ed0a8f8dcbee07040089000000000000000000000000000000000000000004c200
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk26 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨37,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 512 0x25b5e3938f02ddd18dc08301cd91bab9cd0485ace4e6c102f4ed91e08b0502d3eff6e6b8dfba8f05c996f79881c89e0c8b9e9cce90ad1d98dca88ede4fc0cd8def070400890004a4f3eb9aa0e0acb20898d3dff583acc51198ba9d999e8625a5ef91e49f0704008902d58f9d9bfd0105dcb1f9c7b2e4f8f80aa8aee494c5f6ea13dabed0c5e8f029ad8be7fbae0704008900000000000000000000000000000007efd5d09c8bf39910c2b9fca1e2ad23eba4e8dac756c6dddfeb01ebdbeef505bdd5ef0704008900000004daa3d9d0d6838ce808fecfd5a1e1bd9d12eeb5edd5c48728f688af8187070400890006a3ccffd2ad9ef5f40ba8dfc5d5afa7b615cfe0c7fafcd62dafdfcdc799070400890000000000000000000000000004f8a894f9cbc685e609b880a88384eee613e6e9c9bf83e92afba3fac7c867e1a48fdf070400890ccdb6a1a5c10105e687f2c689c4d4fa0b89d5e2bda3b4e0179ee49eb0ebe432b5e29297b607040089000dfee8fce7e3dfd11adda2abca8af1388b87819bae79d6f380af070400890000529ba2a0baa1239dfcb2bdc50bdfa9bbbf970308ce8584a6eceddd840fc2e39bcbb9b7a61dd3d0d3a39fa63e9cccf3fea90704008918a68dfae70112d5b6eca1e9b0f621d3d9eeb9afbc40a5d1f1c99b0186f4e0a4e3070400890000000000000000000000000000000000000000000003fd00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk27 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 428 0x4adb58de1e99ab7a808a8f4df899b91f511bac8f3c7e4f525eff0cd92fb070400894ec2abcfafd31a968ec58ff10205e7e0fbad93dae5c30abcedf4828aa5b11481d1fc9af38a29ff9fb4f38c070400890407000000000000000000000004f4b9c9ac97bd929809b0cfb693ba9cea13d7aaedb7c1b62ad9d6bbc28c07040089000becd2e0a7b0fd9116d1bcd4d2f0c92fbff8ffa19c6786b1f1a307040089000077b495b9a0e77ec19099b5cd0207a5aafcb4cea7bbbe0d92d189e0d3be84198ecad3cbe0ac34d9adb7e6990704008904e8fbbb810110adedbd8ba9bfe91dbeeb9d80cadb38abd0d5fd98070400890e9b94afff0113c29eb9a1839beb229cbcb3a6cf973dd99894aff10704008900000000000000001f86c7b8f0d70109a8c39fb4a685a28a10ab80b789a4f2ab1db9d98ec6ea8938a1e7b0e8d2070400890407060000000000000000000000000070efb2a58701078bce9faaa48ec6a00ce4a0f296929dde18b5fdf18680ac339fb8b4c7a06f96d3aaaa0704008900118ea7f299899d9e1eecddc6d4eea43af7ec858b8c7bd5daa7f9028ca6b4d207040089000000000000000003a900
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk28 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨31,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk27 (.nil))
      400 450 0x28a94c49cd5028693deb9b1028493abc7df028092c5e4bb01fe9292f2e905029ff2abe7fdc4f2b504dc8da7bce7f9b60a9eccccfba0af18dd9c82a9ce43ac95eb850704008901809abde8b5688d96f2e70203bedbb6e288e9e2cd06d5b6a7d68d859e0dfee5afc9d3fb1ead8de9b18c49a6f3bfd40704008900059fb2f190a382b2bc09bab4899f9287ee1288b5d0da87d925f4a4ffb0aa529efffecb07040089000000000000000000000006d5e8dfe0c4ddab0dffcf9ae1d3a71eaef3b7f29549ab9e84c101c7dd9dff04d2c58d07040089000030d0fdd6ad0103ea90fdc0ec8dcde407a8afdcd5d696890facecc4c6d49921a6dca3f4a750b6efe2d9070400890005e0d388bbbde3be810ab085c3c5b0a38313e9948eb4a6d029cbefb9c1ca5a9e8be992070400890000000000000000000000000006ec9deba6d0ad88f90cabd885f9f5e8cb17c9f4d092f9e831bcd59fe4c26baad592fa07040089000000000007dbf293cad19b8ebc0df4febcc5d3a7e21acabe84ee91d837e3d1f59bbc7981b1dbbe070400890012d085f5d39fe5ee21c9ffedabdbbc40938d8c8ed10186cdeda88102a48482df070400890000000000000000000000000000000003bf00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk29 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 512 0x3d0c6c4a8d2e693e406f7c0889fe6e3ca0ec6a5f3f798d41fc89e95c5e44c9dc6b8e7070400890004a0fbd2c0f5c9a383089190c1f6a5b2911188d581f89c852583ce919ccf07040089000aa396e197aad7dc13d0ca868a98962998a5efb0cc59ae99e09c07040089000060b780e2e0892092aaf6a0830206a9aecede8b92968a0bb391aae58ed6e415e3cd879ee4ca2dd9b2bdadd40704008924fd938493010ddaeecbf4abb9bf18dbd9b48f84ad2f9c8aaaa0be638ad4d09b0704008900001ba299cb8e9901088a90ed8a99f19dfe0e95a2e7cbe09e9419c4ffd3ffc6d630e59fe988d10704008904070600040701b794fd839d01f58fbeabdf0216c3bdecb0e7bac324bffcc1b6e3c23ffff9f0fc8507040089000000000000000000000000000000000000000000000006aff4efb4feb2b5fb0bbef8c7879892dd15fa94958fd2af2e88dcd6a4fb070400890407000000000000000eebdaed81e7b0aa1ae0ea8cd2cac4338efabac5ea6ba1bde7f401e8d9ffc407040089000003d0eff18ce304919a8495a7708998fec901b0b3ac878d0591eeaaa6af0509b1f5f5bdf8b1f3e710bbbd9cf3cfcb961dd7b2f1b3ccdc38dac6bbff9676ff87a3cc070400890ffad9b28cd5010a86c8ec95baa6bbf111cff3ba948b86821fe2fd9ba9cfac3cd9dff788e20704008904070600000000000000000000000000000003fd00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk30 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 630 0x4073cfcf9a2f74ff094e0fd0206f5ad8481afb6d10ec1e4e4df9a821fbeba8ed0d307040089649980d3b95cf9c1f1930208daf2b6c49186fe10d1f9968489cc22f5b2dcb2ba07040089559980a6df1cb3808cf5020abc92c68f8db8e212f084cbf796b02487daf6a8b2070400895dc8a38ea11f988bda8b020cbf81f8b1dbb9e015f3e0aae1d8b327bed3c48a990704008901abaa90c3c5398e85c197020eda9888908baaff17e9cfbfb2afbc29e3a3f7f689070400894798b38d8b17ddbbd9d9021196c9fdae8cebda1abec9ff81d9922af5cc91ec800704008902bbaf88ed3cafd1adcf0214f2e4a3b9d385ea1e86f0c9ffbfa42eacc4dfcde80704008900000000000000000000000000000000000000000000000000001383eef7a0bb0103f4cf80b6ba86e7ef07bcb3cba8fe98b50fd6f0b9a9f7f92281f3fa99eb070400890009b893b8e4e0adaa12848e9ca080cf25eb9ff890de528bb1e1ed0704008900005fb6f9c18da912c5dcd9ccf502a0ff96c4b4db01d48df9dcf4a701add5aba9948d0505e7c0d9eabcd3e9940abcb3df9fc0a3d61480e2edaee7d129fdb6a09f82070400896cf08df1f724a5afa5fd020ccc898e9f83979c16daa2ba90a2c22bb0a3a0dc945b82d6c8e60704008900002cf5e1c2d4c50efccb969c970207b5fe9886b9dfbed80d81dda1b3d1fbc517bb80bc9c998f2ce98ab9ddf607040089000fc8a6fbf299e0ed1ba5adc498f39e3199f0de8cb05dffe2eb8e070400890000040702d1ae9280eb03d397849e8f04948bbdace10595f4afca8505d6e8e8d8d705148cadc083ab8f9b20c7eefeb681e0398c859ec68d66f787d2870704008900000000000000000000000000000000000004f300
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk31 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨31,2,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 432 0x40731fde1e8933794b69cd10201c5daa7a7c78e94e3039eede196938efc078483e8c1b4a110fdd48af2b82e9fdfc6bb070400890002bf98f99ebaed99d004e1e7888cabd4b109ffcbd69e8be815d887fc95eb070400890003a9f4add495aeb2be05ffeb8197deb3900bbaf4c7859dae18868de0ce880704008904070da7b691b4950105a7cebda3f5ac94cd08cd92cccdd1c98e0f8ae39eefcacb1b98eae6c3d90704008900000000000000000000000000000003cd8aedbaf993cbea06bfa098a2948dd00cb48880c1a0cf1a84a9fcefd838bdbac2f5070400890407000000000000000000000000000000000000000004070002f08c8ff6ca99808605bf9cf2be9ef8a10bc3cfc288f3971981acc19e87070400890003eb938d90aea88dca06f5b9f080d3bf980d9bce8bbcbc881bddcde9f4a507040089040700000000000000000000000493cfd9d683e59c9507beb5c5dbffcfcf0ea7818598ea941e828ee383de418fb7f58e0704008900000000000000000004c2d2f792e09bd1e00893998ed7f1fbd20fc8fcb2fdf0c620d5fcd1e6bb46f0e0ebf8070400890000000000000000000000000000000003ad00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk32 : (⟨[⟨3,3,true⟩,⟨7,5,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 451 0x3b010085040701b2a2a9ede905e3ceaaafa30209d096dbd8a5b1c99f14f199b5c89d85c232b883b6bfabc20189aeafbac4fa0398f29c93b4070400890407050004070047f79ddb8eb8f8d60189b5f7e7b0ce9402a0ae83e5c2a204f1cbffc6be07040089005ffdaf948abedbfd01ad84a2c4d3e7ff02cac98eb2f68405b5d495e8d9070400890407199bc1a0dd01019993b1dd94a1f5ba01f892b9f1d6a6d803b38d88c9899e0690b4b3c0fc0704008900000000000000000000000000000067f3b6f6a5e0c8b401bba8b7e08aafea02e5eddd91accc05eef4f7f1fe0cdd8cf0c2070400890407000000000000000000000000000000000000000000003c010085040704000407000182b295ccb7a4e58c01eb89a8dec39cae03c18c8986ddf707aeaea7fd9f0ffcb98ad9070400890000000000000000000000000000000000000000000f8eba87a5e0e8e3f61fdb9799e6a7beb244e6adffc8a1c001a6949892a2ac03c4c1f0868a0ac382cdb820edaab0070400893a0100850407040004070000000000000000005dfbb38bbfbda5a901b3c1dbefe0b7f302f8d7c4fdb18f06b19b99fecd0fb5d2cd9929ff84a77d8085070400890000000000000000000003c000
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk33 : (⟨[⟨3,3,true⟩,⟨7,6,true⟩,⟨31,1,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 509 0x1d28eca98a4da9cd303c7ebc880cfd0d908ccf2ef8dc9f517b69893ad8b45dcebceb1070400895bc0e1e1d10193c3cbfafd01afc58187d301e7c7eba0ff0283c9a0add50502b7ef86c3efe4c3c6058eb4c8babec0800b8bdec289dea81ae4e6d7909b48fa81ed9c07040089018a92f0a2b170afbfabbb0203e3f5d2c595c5e8be079cc0a3b5e89aab0f93f897fbb4ea20f0d797e4d14fb4aeaaf2070400890005d7a9bbb7a1b0f0fa0a9f9dd7a890f4f413c9858ff0fbfa2988bd8eb8c4598bf187b40704008924d9f0a68d01b284fbc7af0207e5dcc6a7affadcc40dd5b7a8ef8fdad118d1f3faada5a32f89afd6d2d262e3b3e3f5070400890000000000000000000000000000000000000002c6f2bdfdeaba80bb05adf8cfd9f094f70bd092dabcbd851c8a81dabff14cbbf9e0cf01e3d09cfd070400890004c4d4e9da998bafc108d5a9d99d83fed91297e1feb0a9ec27ba88d3a193070400891398cac892cd010686e3a4ffe3fb97d40af4e3d6c48eada614ecbcc1fcb29f2bdfb5c597e7070400890407000000000000000000000006c6cae6ca85f1e6ce0be7e89aa491e9f416c89efae7b6fc2facc9ade1a966dcaeaae2070400890000000000000000000790e183abf3c7dfde0cedc4c6f6e7e2cc18c7daece1898133c4d1c2d1f16fe7acc2af070400890000000000000000000000000000000003fa00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk34 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk26 (.cons blk28 (.cons blk29 (.cons blk30 (.cons blk31 (.cons blk32 (.cons blk33 (.nil))))))))
      400 543 0x330100850000000381e696a4bddce5c906a9c5ce9eb1e49d0ddca69ac6a2972191d099bcfb5a9fd4fbe5028cd2acbf0704008901f8b1f0f08901b8cf8aaccd0198ddd78aef030592d5ebef96dbd8aa09eaadc6b7defdb314d0be80f4fbd52ce0c18cea916c8af1e08c0704008900000000000000000000000591e19a84f799e8ff09e8cedbe39b90e514cceab68af7e92cd8cad6fbbb6bf7dfea8f02a5f9ef9106eb82c30704008900000000000000000000000000000000000196e582dccfcafbcf02c791b3bbf6b68d0696889bd996d910e7d581f2e73284fa8bc5019c9bf9fd070400896ac7e0e5fb01aed6afb2df03abad96ee913a9ce590f502b6f3cccca70501b080e4e7a8ad8d8d02fdec81e0928fac079a9897c6b0c413cfbf91eb983ab489ac8e070400890004a4e6bbbebec0c309a6cf8e89dea916bbba9d95853d9783abfb01b68efb8107040089000033fddcb4c77c8a90b2ed020291faa6dcc5f9b3f704beeddff8e0b5a009df92fddacacd17c3fdc5aab4408aebd7ff0704008900000000000000000000000000000000000000000000040704070000000000000000000000000000018ccc8bb1c101839faca3eb0204e080b3c9b1fec6e00989c7bab4aa80ff1385af8fc5f7c829a7ecdebcc563e2d3f2cc07040089000000000000000db5ffe7eeb089af19d292dfa198f535e790a082b974ddc891ab0299f5a4bf05ffe2e111edb3070400890000000000000000000000000000049c00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk35 : (⟨[⟨3,3,true⟩,⟨7,1,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk0 (.cons blk2 (.cons blk3 (.cons blk15 (.cons blk16 (.cons blk19 (.cons blk20 (.cons blk22 (.cons blk23 (.cons blk25 (.cons blk34 (.nil))))))))))))
      400 686 0x410100850015c38fe680d98da92ed99be1d1e3fb70e3c5bbc0cf02b391e8e0d10792a3978316a6a98b07040089000000088691c7b5ddfd8de511baefedb1a995ef2a95b7998ab7f372ebb1c783ed02d5eca8acd7070400890000004eabc5a19e819501a9fad59699ff039abbc8efc308ddeebe9d19ffcbe70704008900000000000000000000000000000000000000003a0200850029d2b8a0de93faab57b197cf97b4a701bdca94ef859503c9ed89abc109def5a6ff1cffe08d0704008904070407000000000000000000000000000000000000005aad96abd0bdf1fc01acced4daff81d202ea9ac8eafffc0691e799d6dc07040089000000000000000000000001f59d87abf7a9f903d4bf93e1a6e307d788dbe9bf10d4e181dd289ee7e96dcbd702c69507040089000000000000000000000000000000000002e4fdd4fb829587ab0686bc828af195e10eceb595f8bcdd27e5f2ece3a376bb9da8f90704008976acc28af9bb27b9c0d8fde90204aac5fa9da8d6abb5098bd1def489e7bc13dcc0c386d6a72fd0f598a3b007040089000000000000000000000004aad097dfbf93a0d3098be79adfbb88ef13dcef8cbbc9ed2fd1e5d5d3b90181dee1928703829a89a5070400890000000000000000000af592bea383a6ae17d78bf3c9e8dd3998b088d1ce019be0abe0ff03cfd1b1e90ba7b9ad0704008905f8e8aac1a362d9f485e70986d99fa88903f0cae8eccd01a5c3cdceef0506858ed2f2e0a3f2bc0cd6a2f7b1ebcdae1bbfc0f895acd242b3f8cdd7dd01b4ece3d8fa0704008900000011f288aa91a3d9bd25c5b0f9febea151b99ea2d7e301c4d9f6ff970497d9d7890cbad2ab07040089000000000000000000000000000000000002b0a7a5bb93fd04fec5ee8ae10ae9a8f5a31a91d6d74797c901d3eb070400890000000000000000000000000000000005ab00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk36 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨41,2,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 411 0x1b6d8d39089016eb9f6f6fde9cbd701e7e2bcda98e88003f6e99586f6ed09beaea4add4070400890407000000000000000044e6efe488810c84c6b9f9ed3ce3ebbdb6e30481c293a8cf34e0e796e5c50578daa4cf86c9bbbc01fda4a2efa989a704a5bfc0e6d4da0aaf8af183fa0704008920c3d6a3d739c087e19d0202d5ccb9ea82d38405cce5d5d689d90c938a90d2c607040089038ff18ed918afb0c4f30203ae91bbf9a4f48206b5e0b5b29cb50dbcaaebebb60704008944b5cce9bf45bbafa39502048584838e92d8e607a48ebbd8ccf40df4e0b4f3db0704008900000000000000000000000003f8b6ce829b0101c1838f8189f9978f02f0e1d489d9d8950685e68cdff2d90d8edfd69e8b070400890003d1e9ccb8f59b8106f9f7cbadd89c0ecbb3cca5871fd3a8abfa070400890000000000000000000000000001baaea4a3daa9bf8e02e484aeb18dfefc05eb8ba0a3f3aa0cd4e6c1d8d607040089000000000001d28e8fc18786b1a30391b3e891a6a6f106caa5b0c5efe50ea3ac9b9bef0704008904070600000000000000000000000000039800
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk37 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 549 0x64acabbf9a8ac9e501d2c887aab2c4a603c8e8a1a1b2ff08cfa08385de17bccca8f50704008904070407040707000a8b8faedf010399a080f0e699c8068decf4a7ddf70ce8cdb9a7a0070400890690a79fc90103ebf6d69eebad8406f6edb18e90e60d9ea58484810704008900840000000000000000000000000001b7d5ff9bb3afb9d902def2cedeb0bc8305e0a787ebe7df0cbdb499d8bd07040089040706000084000000000000000000000f88bae9ec970582e8f8cedd027db3afa9d7e98bc2028791c883c4efac04baefeeda8eec0ae2dbb99fcf07040089040700000407040707000407070001939a898f01b4e483850204b19ef7d3d7bc9808b09cc48ed6e711c9f4c3b1d0070400890aafe6a6990109eab8eafb80fb12e498c2e59a0704008904eb90cce7010bb4b5958cb7fe14c8eea2b6e807040089158b8b85e3010cb4bfbed4fec015e1a7b7c2c60704008900000000000000000000000001a0b0e5ff77a8ccd50205b9bbd9c6aae9cb09e9b3dedeacd912e29a9ffce407040089040707000000000000000000000000000001e291a795f2e6da9203b082bfafc89c84078ac497eea6960faedbc2fa8a0704008904fdb6869d0104b5e8a7f8f0a69b08b8faeed9c79911dc9f98c6ad0704008916a3f8ccdb0105a88fa295adfbc709ca90dab8c4b112a6bad4f3cb070400890000000000000000000aa5fcfaddc6b813d5f6af9fc729a3c1e9b059c6c4fd0704008900000000000000000000000004a200
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk38 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨41,2,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 725 0x4070ffe90e393db0bc4cecef0c90243e68af19aeae3f601938b848ba6d8b502e39d87bad8c607c7b6d09d8707040089000017bac8f5c35095dcbd8719b5afd4e95290c39cad1bb096b48f0501d2d3e6dd85b28503c981deeede8a08cfddc8909a070400896da3b0c2c4bf0170de9a8a87d1f8a901ecc7e2e4ecadfd04819bdad4a3b70704008904070700299cdecb9729a9ddc9cb7cbe93d4e57ccb92d39929c3dbc6b30502d6ccc3f1cdc4c8058ec1fbfbb6ba0addb4b2a4c0070400893dd680f1d12ad98abafd219acf9fd30e9dd8e8ff04df9dcdd505039be7ee8faf809405e6b5eacac9ee0b8aadc3fd9c0704008958b39dd1af3d99cfcc832fcce8c9ad14b39ac48106e6b3c1ab0503ebaca18df3f7ca06ddc4eb938fcd0c9198f987af0704008937a9eaeecb669dea90ef2ac9f3968159bdf2b8a51de9fbbdb70504c2ace6cec6849107a989b39cb78a0ceb8b9cb8e70704008900000000000000000000000000000000000000000000000004071d8fab8b991dedab8eb30202a8989addbfcbd804edc1beb1a6fa0ac4aecef7f60704008926b9eca8b720fbc0edbd0202f4fbbe87c2819505c8c3e5aeeaf80bd792b9b693070400892f8ce482b123ecbe8bbb0203c0a7f8d6f4d7f106a89cdefc9e830c888987caf20704008927a2fff8cf35b1b9bdc5020496f29f9f81fcfc07a9f2b3a38c960d9aecf28990070400890000000000000000000000000000000003a9e4b797950101a7b2cea18ea5aff102bfe6b5fea6e28b059f879786f7870bafeceee1b507040089000393fcf69cc1e8d20683e399a1bae80cd3bb95c4861bb9b4b7aa0704008900000ec58894eec762bf9ad2a7bb589bf4c8f6f543d5a8b695e939b282ace5a30501f8cce3f5fcd2f8b003c09785a29ab48e06d89cde8fd6d80e84d5bd8dfa0704008926c5dbfe8d268497f7af0204ade898adc5df8807edd1bc919ac20f819bd2b3f50704008900000000000000000000000000000000000005d200
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk39 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk37 (.cons blk38 (.nil)))
      400 570 0x38030085109a929bc08717d4b0c294fb1bb1bfd5bfb522ebddfc94a926c8ed8fbee3051087e3c2caaffce8e422ebfefae0a2d4945493a6c5b899d701e596cddde5a005aa99cfc9de07040089003289fba58f81e3e76cd2ae988f9bd50286b19698b88105caca80c2bf10cf8ef2cd0704008900000593c8e3ac8301dbedcbe4810218ffddf283a39af98634ba98f9e18d848371e6b1e5b8d0a40292eb9a88a88c05ecbf98d7f80704008903a5defb8ccf0c8ea9efd9c5024de1befba392bcea01a3968282d6aaf402e28084b198c406d6f8eb98c707040089006ea689b196adc8c501d2dbebdc84c08803ba94d3ac91e307bfa1fa9ece07040089000000000000000000000407000000000000000000000000000000000001a4a4f6b4ca8cfb02e4b689c8ecd106dce5ced48d12a8a589f336c2ace901aa9a8107040089000020abc1ab99ff21eba496ba9309e3fec6f39d0ba3e1b293b124eae9ecfabb0513d8b0f3bfc18584f52adbf9a3e4f388da6795cdfad4a4aa0298fc9b8fb4ba06c4b0a18d8807040089003dbcc0c09b91ecef0185aed3c3dbb5ed02c28b9ea18fb906ed96b7968714b39095a507040089000000000004d6b08b8ee8ff0a9295f1889d18bf9aa4a942dab79701c6c8d50704008900000407000000000003fabceabbe9b5a207c7cc8cadc1d80feeaeaef4b622b4eda2ba538e91bf0704008900000004d2bd919cd4cdbf08efdbfad992a512cf92e697a928b29be1fb07040089040706000407060000000000000000000000000000000000000004b700
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk40 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨31,2,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 457 0x19cef9fb8f22cbb4bf950230f6d098f8a5a7c26a92dbc5a5c1d90280ad99bad5da05ba93cdc0b30704008912b9b1b39b1396abdc9102458ff5c0b9b3e5ca0191868fdfaf81cd02bad785faa4ec05f7fdd9a08407040089040702e989d586a7010182e998c7abb6bdac01ebecc1f3fefbb203c2c9caaa81e407b1bbfcbef607040089000000000000000000000000000004070500040705000407004beca7f886fffe99019f93c58ee6e8ea02d9a3f188a08b06c1f19d91ba07040089040700018fc5a991cabfcbcb0282e3ddff9fc5c103eeb19580bc9a088db2da9ea707040089000000000000000000000000000004070c9cbfd2a50101eac595f4feeeca03ec939fa5e09708abdbd38aa00704008903f8e8e0eb0102a7aaf292f6bfcc04b49cb9cca3a3099ff8c6bfbc0704008907bda5d1dd0102e2fff2c384d69804ffffe7da9ab209c6d7c2a6c5070400890ddc8f81a30103a7c7b08b9197e105e6d6c9e5f7c00abaf4b5dbe20704008900000000000000000000000000000000000184c6aa9bc6fad8f501fd9da4daece8b70493aee281e4a30980e5bacdc907040089040706000084000000000000000000000407040704070600000000000000000000000000000003c600
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk41 : (⟨[⟨3,4,true⟩,⟨7,1,true⟩,⟨31,2,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk40 (.nil))
      400 429 0x8c2be978099f0bcf112bde6adc88489d32cd1d0c7b2e5c779c8c2f0ded902e9efd8f99b0704008902f181f2cac30797b0b4a7e714c98385a7c902b2bae6e2cd0fe48db7e2af050cd2c4b3e3d9c58dca1ac4a2b68bfaeb9739c896cea6fba0018b82ebdef69802facec68dac0704008903dfb78ddca303fcc3d687e10213cfa7fcd5e1f0dbb225bdddc7fbddb1884ed3afabffb7a601aad189b69d8a039c8ca0b5cf0704008900000000000000000000000d9f9fcfd1dff888d91be59ed7afdea5ed3ca5b3b0c4ed870191cea0a7f8ab038cc7bfbeb5099cba84af0704008900000000000000000021ae9985d2c398f648b093cfc086ef01aee5e6f7c68e03dc84f4f6c50b8985d98322c7f8df070400893a0200850036d7dba79088b4c772dff6939382f301f8f9a9c5dfb904d99de1f5d50ce5b38dab268a8f91070400890000000000000000000000003a020085040700000000000002edc5c2929d014fdaebea91a3be8301a7a19f8efcb19c02eaef95f9b78106ecaea6c2980704008904070000000000000000040700000000000000000000040704000407040000840000000000000000000003aa00
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk42 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨37,1,true⟩,⟨41,2,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 475 0x56cda8bcc001078aabd8c1f5a4fa8a0eedeaaf9fa6b08d209e80e6bfc8ac4decd8f0a5c401d481f286980704008904070181bab3899f011681ffabd3d7dbec2e9995d9c0b1da649cc98e8de601f2869aeabb070400890000000cf8ab96b3ff9697cb18dcaca39580aaa933eff897b6c7fd70c5a5a3d1b7070400890407060006a8be8eef0aaa9ab8bd0229d5d1d7d4b1edc64b8fc9acbab294018fc286b2c5bb02ad92feddb40704008902ba8ef1a8d502e7d4acf5af0233bfd398d3cb929a5aa5fb89f4e0d001a2e4f1dbe4ba02b6ffe4db9d0704008903c1bee6c9cb03adbabac5c90242beddfc93decbc06bddc5cfd29ae901bcf2f6c9828802d4c696d4da070400890000000000000000000000000000000000000000040704070407060013e498edf5cd0114f5e8aa9cafe784bc25dbce8ee99ea5ee4886f2ecc791d9019798fbbe82aa07040089002dae84b2e0b9a0b451e39be0f497ea019c9d898ba4cc02c7e988c9fe07040089000001e19fd3edf9013887b9c49ae5d8b562a5ce8af1cea601b19aabb5f0e802d2c5b6a5f6070400890000000000000000000000000014aca0ed9dbb8ea1d524d6ffde94d4f7b34689c6979df6a1019385acb992d502bf80e0b6bf07040089040705000000000000000000000003d800
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk43 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨37,1,false⟩],39,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk42 (.nil))
      400 452 0x40717a99b82a70108f5d4ebda86e992b311858b94b9b593a423e0dac8a4c5bc4dc990b4d7ee01bbabe481c8070400890407000000000000000004070000000000000000000000000000001190ba969aa7ced923f8c7dad4cad14dfcf09790ad01bca8e185850480ef80810bf6d69d259e8d0704008900000407040004070400040704070023ec80eaf2dafdc544bd92e5878baa018fd8b89bb2ba02b7de9eeb8805f0efd6ba070400890000040704070500000000000000000000006091f9c5af010eb188ffedbaf983fb1bbda2b1b2c6cabc39d4bfe1ad9cb47d8bf6e6ddd602ae8ea8ca9007040089040700000407040706000407060002e0ea9cb9a70144a0cbdaeac587bf7b86bce2ed928501eb8abae4fcad03eda4d1b29a07040089000193fed29cc8f2c5028ae68ee9cbb703fdda81c9d008adc5a2d807040089000000579ae2c5b1b9e08b0198f589dbedc0ac0293d6d683ac8a048ed5abfed3070400890391f2aaa90101bcd5fac8e7e5ca02cae990e3ceb904d4b4c2a6ef070400890000000000000000000000000000000000000407000000000407050000000000000000000000040704070407050000000000000000000000000000000000000003c100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk44 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],49,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 458 0x3390f8c2d5010c97b9b4a8d4aaea9f17a39facc684bae630ebc3f0ae9e9e69fad296bd9401fff387d5ca07040089000ea6f588fa96e6d7a41ba9eef8a2dd9dee39abe4cc8e8f8a7cb3cd9cb8c8070400890407060015cc938afc930184d7d8cea0f102159f9ea5dcfabe999e26a6a4cb9ce29d8c4995c7e7cbfcc10199c4a9c8cbb10704008962b397cca1012e87ee81dddec0a6538593edbed090019ed2b984e0cf02ccf29fc6dd070400890000040705de94d09dc906ddd0c4c0c30249bff8829ec8cde7778b9ee88ad1f201d0e7eff28f8602f8b9bba5fc070400890000000000000000000000000000000004070407060004070600040744cbd0dae0ff0147ac85a3cbb7dfb47d8caca9aead8501e1c3aa8687df07040089040764b1e385a2d501628c83f4f2b7d2a70197a3c296fc85c201f58de6aef7ef07040089000000000000000000000000007da9ed8ba2eedd01e1f8c2eebb9303afd392ebe20789e0eaca0704008900000049edb1b0bdd6ea9f0181bfe6aeb7c5de01e9bb90f0c79803be8294e4a7070400890407060004070590e398e10101cdf5d9e5ae87d202cdd2938dc5d504c98281f88b070400890000000000000000000000000000000000000000000003c700
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have blk45 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨41,2,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 677 0x2dffbefbc10105ffd5a3a0ecafbdd80ccaebcc8a95e1bd1ba6da9ec5e5b241f885b484a201b3c9d2e7c207040089199189a5b8ab45b8868d9df90206ed80f68e8ce3abb20eb0a3c1a3f0ebd51f98bbd7b1d2844baa97b19ebc0704008901a2c786afa50112d29ed38a889180278f98b8e986c254ef87bcadce01ccfba7e3e9070400890000000afaccae86e7ce879914f7cb98f7ffa0c32bf6deeaf1a69f5fa6bec7abfd070400890407060001b78cf4edba83019ceaa8ae80c10210a391c8c5bfe892af1dabc1f694ddb4bd3886dbc6ffbdee75cf91f9d98b0704008975c2c396b10123a4d6bccecccfce3fcedecce9d29879c4a3c4b8c901ff82d793e007040089000017ad8fb7aaf30114e5d4d2eeff86b08b24bb82f1ded680cc41dde4e0f0fe927dca8cf4a884070400890407060004ab80c1aed901b98095e4f30238a7a6aafaf3f0b45b9dd396cf9ec3019ffbf0c3dbc402a0b2a1b3da07040089040700000000000000000000000000000000000000000000000002bc91e2b78969b0cbbd83020a95e29686bfe6b0e613b6faccc1f493e328e2c4b3b8bb8258b9c8bbc49901d5ced39e9a070400890407040706000ae19694d7cf0111dbd8e5adbfb9b5901ff89ea2f2bca6c63d82aeafc7cb83018084fabe83a2070400890026b4e9e0e2eda1b045a091cba7b2f20184a6bcacc3c80295ced0bbe60704008900000016d1bbc3bae99dadbc27d8bea5d0ac9eaf47c797fbdcc8bd0188da938599ee07040089040706005b82c788fd013da5e0baf39c8f9163a88ddac9a29401ae91dcb5cdc702b9f8a4e7e5070400890407000000000000000000000000000000000000000000119df587cef4dcac8d1f88ee8a9088c1bb3badcad4a6aaf97cc6bc91b58d028e9b86e6e7070400890407050004070000000000000000000000000000000005a200
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk46 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 605 0x1a682fdebfb010ac8b98881faa7dad31497e3bba0b2a1e22aadd98d8fc1c55bf2a9b8d5d401ddf78fc7cc07040089040700000407040706000407060000178d9ef6bfb7a2b3f829d3aeded1f3eed24fc9a5db81dda501a6fcb5f9dde6070400892dd8d2819301328fd2dcf1d89fd25aae9e93d0c8c001acd0d8969be202ea9ee9a488070400890000006cd6bad6bcfab501c3f6819bf39f02f6a69d89a60691b4f7d9070400890000004085b1a9d0d08cee70a5bfd8e3a4f801cab8e4b3f09e0382e182d7cb0704008904070600040701dbb4ae8cc2d9016389d0e0dda0c58401a0c3b9f7badee50299bcb4be96a4070400890407070005cdeceec10101d0c6f8b6c9959402c1d08cffabb004898edfcb8207040089008400000000000000003ab98090cb017780b7c6d1dfe5c701b7c2fde2928f8502a9adabaf9bd60489b1d8a8d3070400890407060000000000000000000000000000000000000000000030e1b6c8fcebc59157f4938795ac9701a7f8d2a0e5ed02e0b3dae29105fcc4e5b3070400890407050004070500040703daca9f85bf019e98dfd7950263c188968dfd848201a19da2a788888c029ad9f2c0fea603fdd4c5b68007040089000000000000004fd6fba3cbcc97ab018bdb8ec1f4e2ba01fbeffda9a79803e198e5efaa0704008904070600040720eeb0d9df95017ba4849892e79baf01c7dfd2f891c18c02de9ef8f0bad90704008904070700000000000000000000000000000004a3e692af016a9f82f2a2efcace01ac91ee80b8c08902adeadb97c8da04a093a7ff9407040089000000000407050000000000000000000000000004da00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk47 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 585 0x4f5bfe3c7f501159cc5b3afcfb39eb926a1b6e7b799fafb498ca3f7a2e39a0199b0ecfcafdd07040089678ed9abf702b0e78290fd022e85bab4b6cfe3f85380e9a6d0b99e019eca95cbdacb02cce0f0ba8a07040089000001cab2efc501319de082ddd6c0a058e0f3b5ccf7ea01a9c8b4b0f4ad0704008904070700040702abd9afef8f017b9991c5b9b9f201d881ff99aae80385b7f090e207040089000045e3deedfafd0150bc909ea4b1a2e30182b0e88a97a7a201e4cec9e4a1e507040089040707000407040707000407018aeeb1ed830101ce8aa4869f86c402a8b1a6f3b3e503c989dcb0af07040089000010e3a3a7fde50101a3f686a7cc94a59a01d8a7d3c5b3d68c02b78cb8efa99607040089040707000000000000000000000000000000000000000000000001e1f9d8b5e7013aea98d6a7d1b4846793d08b8890b701b9fbdc8cddf502e3a3e1cfd60704008904070600040743bacba2f38503b5b0eac583d7025b80eaa3cbb3d2f60193ba86f79de8d80282c69dd88a920704008904070700058df6dccd0c8bbae6ef0201bfc8f99bf7eec502a7b7b7edb2cf03ded6caa5ec070400890d80bdecfb0edca7eca90201e98887ac86dbb502cf98c48bcaa80484f6839ccc0704008900000000000000000000000007d6ddc284cf08d4c7a2e3c5026da8e69784e8d3c201a8cba0d4f0a5fa029193edd0e88f03defabebcfe070400890407060001c3879aebdae1010190c1fd8ca5a8a1c401cfebeac8aa94ba02c0c3ccb883a2070400890000000004070600000000000000000000000000000004c600
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk48 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk47 (.nil))
      400 437 0x22fec6a3caf101078f86d28af5d4ecb40ef7dbc9cfc8de8620b3b9d3e583da4ea0bdfad4c5070400890407000002e2addfd90116db8bc2ffdbf3e12fd48fe4dbde9567b2959de0ff07040089040707006d9dbab9011feae2c7d5e0aaa23ce8d1a7bec9957fcefcb9d79607040089040707004fae8ec90127c7f4c1d8f4faa947a9a6e4b4908b0188a1879db7ca0704008904070700040701f7cce6be9b0162ffeb8198dec401adcb8e85ccd102b8f8fea3a307040089000006cbb78eece10140d58996a9eddac668e2f9e6cdc59101b7db8bf6c5a20704008904070700040704070700040761f0ccbb9f0101a5cdcf8dc3c79a01ee96bb8f928002efa7a28e84070400890000708fcdcde9010183dda2d7f280a1a901ade9f6acdcafe501f9fff28fb5d8070400890407070001b0b4d1e9dea10101abcc8680cfd6b7f101d9bbcfecc1becc029efbc5deaee2070400890407070004070407070000840000000000000000000000000000000000000000000000000000000000000000000000000000001f808b86d5c095ed3b9ce996a5a0df7ca3a691b2eb028dcedfe0a1070400890407060004070600000000000000000003b200
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk49 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk46 (.cons blk48 (.nil)))
      400 621 0x189dd6f099cd0103ecbdcacbc2f881f408acb7c098ffeecf1494af8cc684b836f3b1a4f2b5070400891edce6aeaf018deaa8c7e5020bb8b1b4cbb996ac18e8fcc6d9f5bc3bf8d8a3c0f901a39feafbf0070400890000040752a9b7f9ab0110958799d0b493a921f5d0949a84ba49cb8fc3d8fb01b1dc88c2ea0704008900000009c09799ca879afe871293b9d8fe999ebd268bb88288e7a152d19c9ec2e30704008904070600628698febf8d01c6939e93e8ef020e8ea6dda9c0ae9e9e19b8b7b3888f89b030cd9faa93aa8e65feb59399e80704008943b3e784df011eccb9c6b09bd4fb3794d28f8d819169b0fea8a88a01dd90e197d707040089000045f1ccbfbcbd011283faa9fd9fe3f4821fcee9e3f494d3f838ffd7f8cfced26cf283dafda5070400890407060004a892cdc1b704cee3c8f2bd0230e9cf9386b7c2a84f8dfbb0d8998a018adb8ed8f0c001fa899ca5ca070400890407040700000000000000000000000000000000000000000000000000000407050004070500040704070011deade5979ddba6259c83e0f3f2e050dfc2dd8ac801c381a193bb07040089000004070407060029a7ed89a5a5010fbe82c4cfe8bbae8d1bf59c818ff2b4ef35aab9aaa297d46ff4ace18ae9070400890021c9b89785df82c83cc3bfb69595ce73d197ddf6db01f2d29ce8da0704008900000013e4bc94d5f7abf99122d8bfb483b1d9a23ec5b39b8bc28c77bdf383ff8207040089040706000191f6ddecdf0135c9c596ddd096fe56e6f9e7a1b5d901989a9bdbd1aa0292b2efa1c4070400890407040700000000000000000000000000000000000000000000000000000000000000000000000004ea00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk50 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨31,1,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk44 (.cons blk45 (.cons blk49 (.nil))))
      400 574 0x4071ea5f7f0b772dd9eafbd02049cbbeee5b2f7fd8308ee8ca7b7b29da2139cb4de9d86f92eb690a2adfa7eb6e89c930704008927a0b9eed30106c6d498d3d9d2c9ab0cc29b8ecfd5a5aa1aa282aba2fcad38fdefb0a98c0189cfb19ba40704008904075cd8dfa5e7010dc19bf0a0f2d4bacb17d886e6938db78c2ada9ea4a9d3d251cafae7e4c401ab998c98d6070400890407000000000000000000000000000000000000000004070000000000000407040004070400450300850190fb828dc1010b94a8bc8d9ebca4a615a8dccccee49f812cddeca2eee0f7618696a4cba701eab0dcbba407040089001eae98cdcaeaafbd3a80af818efaf079db8082abf0028886c18fea04fddacb88070400890000040704070500003eccc8cddba8f5f66de1b7b5eda2ea01c5f0c788dff802fa84f0eca80699a1a9c507040089000000000000000000000000000000389cc8d188cff7aa65ae8bfadba28401c1d2a9f9dc8e0396aad3eaaa06f1c4d6a807040089040705000407050004070000005bf19be9bec3dec701a18eb4a5d6ec9302a2bab6cedf9504aaf3b8c9f50704008904070600000000000000000000000000000000000000420300850016bf85e8a1bae1cd9828c6b292bff6c7a64dbbfcbaa29fc401a2c7a4d0a69802e0d59dc89207040089040705000407000000000000000000000000040704070500040700000001cacbfad7d7f29b02e39dde90fdfa0580b5cde19c09c7bea5d31487a8b10704008900000000000000000000000000000000000000000000000004bb00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk51 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨31,2,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 494 0x5dc4dae2d10104a9fffa8dcac7a298098abeedab989ffd13da81ed9ab8f22fcaf3c8f9e20181cbfeea82070400890006dbd384eda8c6ca940ceaa898c7a5acfe1af695b1b795d43ab4b789ceb4018d88a4b491070400890407000decbbe9bb89ebe29a18a3f1d4fcd0b0d02be2f9fe9394ba53d09389eb9d01afbd9592be0704008904070000000000000000000000000000000004070400000785969cb39b85eeaa0db9d2c9aea0c89d1c9cd0f8aed99b3d9dc9d187f50193f0bdf3fc0392ddf4e007040089619bf9a8ff010886e2f88e8cc7acde0fb19eb9c386e5e920a495f6cddfff4684dafae7bf01a992cfccdc070400890015f4c6b199d8ced929edf98beca7a457eaf3cda8b401bec7b184f603cc9bbee407040089000004070407050024a8c4bdb30114eafcc9a9cfbabdcc24c4ab8b8bcdf9dd41eeca8996ddc77dea9787fdbc028884c9c9a607040089002d96bb89bee7c2d24f9b8e9492f9e6018ee6faf0859c0290e8ffe1b404bcbcecc107040089000000000000000000000000000000000407001289a7dcb7e7e292d41fd89bc8d3eac6a53990cec5d884bf6d92aef283e401e582eefdee0704008900000000000000000022b5b8aed78ccea83e8699f2e6f7fe76c594e8d9c901f8dee29edf049bd1f7df0a97a3fc070400890000000000000000000003eb00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk52 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩,⟨31,2,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 420 0x48f949cd48a96e7e008d295ba84aec4e512dfe98fa1aaaa2da3e5dcb3ba7ba8a5afaa070400890407000ce6b3a8e3f7b8ea1aedfaafe6d6f43aa2cef4dcc4018cdda1ccc707040089000004070407060005bba7d9a395010b96aa83cb9fade2f91492cfaff7b6dda326bea8eaeddb9050e198eadbd50704008900189da0e085ef83e42bd6ffc6b29ed253b9a7a19d8701af8d9df5f6070400890000000ea3c886bad9aaedbd1984bf9b8dbfdaee2d918ee6f9d7e0569cf0abec9e0704008904070600040741bafb818b0126d4e2bccae58bba3ed2a19681a3dd6debb4f3df8e01c682c691c00704008900000407040700000000000000000000000000000000000000000000000000000407001380a195e8eefe9924a6da8ef88da44c96baffefaf01a5a1c5b5f2038f8fe6b20704008900000407040705007ecaa6a3fc01128983c3e2b4e39fe21fd7dc8dcfd0a1d8398fdc91acb2f26d90d4a8e48501e4ffa4abc60704008900279787c0efe1d09944d9c3c2b497ea7bed8fade78401eccec7afaa03f0c08fb407040089000004070000000000000000000000000000000003a100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk53 : (⟨[⟨3,4,true⟩,⟨7,2,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk43 (.cons blk50 (.cons blk51 (.cons blk52 (.nil)))))
      400 561 0x407040747a2f6dfb50105a7a38bf4dcc1b1c80a91dbf0c6948a9815a38a9ec3bcf52e93d9bbdc866fbbd39ecf07040089040703d8a39881010af8c4eaf5f0a6bd871397deb2dafba28622cb9faead80b0428a82cd8baf018ad3fd88bd070400890000000000000000000000000407000bf4b9d18ca79f8ab714f1818e998af98325d2f8fec6bba547f6abf5cba50196f69d9aa80704008900000000000000000000000000000000000000000000040721edb1d18e0102d2d695a9c8dff9ae05dedfe8ebc4f0d20deebeadc08bdd25e0d2d5e4fa70b1c6baec0704008904070500000000000000000000000000000000000000000af8c8b2e290d0db8914f3dac69ee8af932beeccd8d1b9af5f94e9d1d3ad01e5e9ebe6f904f1f4d6c70ec796e507040089000cd5bfabf688d291891899e3ffed8391b232e4a1c990eb9f6e96a1e48ab8028a8aa68ed007040089040700000000000000004f99df84851ab39fd6d7020dec80d7dff7cb81d21ab9a9b6f6a99ec437bfd0d1d6dad678b3a1f6cfca02a2e3d4acf50704008904070407060078e2b1ebccb301188ff7ef8ba094d3e82bbefdfae080a596538bb7a9c6d8b001aeacfcbe81b2070400890034a79f84de859fb95ea6a5f6c0fce301b493d5ea85d002fa83c0d8950704008900000000000000000000000004070000000000000000000000000000006ac09bfeebb4fb01cbbbd290f1b903aaf8f9fdcd079ea0b8a711bcfecb2fcc95018dcf07040089000000840000000000000000000004ae00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk54 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 467 0x293d6d8a48dabf6ff048ed5b0a6b49eab08d191ca899ff012ddcb82a9d52d9eb2e1a60704008905fea7fa94ed0102c3b4b496b0c180f604e9edd6a6f7b5b40a90bea29b91c815fcdbd9b4a2070400890407060022aadce0c6cd0597ba8e86a117fbe8c4ba8b0303e0a8a098bcaacf9506e1f5d1bcabeeff0cf6a5c1edc6ab1b8fa6ece7f0070400892a90e5c99b010891b5ba93f689e70ed5be8eda80851c82eb9a96ea3ae6bda3fa07040089000001eb9ebdc7b10104e5d9e2a1c9eb99a908b48a8ebeb0e7da0f93fcccccb3ec1cfa9bf1edc9070400894ff68eede362ab8483cf20e3d6d6c5030aafcbfba8d1e6c01297eaf2c3dfff20e4d4c5baf90704008929dccef9cf67a9e1e1eb018690ab95f9030c9ad6e59ea196f313e3f7c7d6a5bb22d7c78f9adc07040089000000000000000000000084000000000000000000000000029cb7f7ddd90103e499b896ceb1a9ae06e8f5fcdb9fabe00d83d5f5f38c821babb08cb0ae0704008911f6b4c79dbf19f181f8f9950204d6b3ae99d0d8a5bc0899a098f389fcf40ee3cdefcbedea1c9de8ea9ab0070400890000000000000008e7aad3a4d699b50ff0b085f6b2df1eaadfce97cb3fd3b3d290018a8bdcb5070400890000008400000000000003d000
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk55 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨37,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk54 (.nil))
      400 531 0x18784c2fb8301fda7e198c734ddedd9e901ab818bf7ad01e692db868f05019495dcf9f8d692b702b6f4f7c0f6f5e005a2c38e8f848d0cdd858cadf422d4c4acbf0704008955c8e0bee33c80b7e0a10201e5f4f094b6dda6df03b79eaaaaecb0a40799d6dd83eff90fcfc995e1a625dd93ddc6070400890002d9c7b5b7a8e2e0de04eefd92e7aaedbc09a695a5ebcff313c1b2fdc8cc2aaa8ae7910704008934facebeb73980b7d2fd0203da83d6d6fe8da1f706bf969d9fc4c8a60bdaba8d8896cc16aedbf2dfe62ef781f0dc0704008900000000000000000000000000000003b7c19acbc1a89d079a9ff4d2f4810fd0e7f8dd8325e09397b766e7f2e902b285cb07040089000004070002de9ef187f3dca7c504f7b5eff1b3e3cf09b6a5fbfb859b13e39fb4b0a0070400890193f6c9bc870103b0ece984ba9ce89f05f6fc96edc1a2d30ad8a4b0b599d114b684c5c8f10704008941c0e19cf90104aeef94e8d3c7bde10789c189b6c3aae80cb3dee899bc8e16aeb3f992e4070400890000000000000000000000000000040728f997f09f0104888ce3fde3f396f6078ffaadc7c0d9d20cec8bbad99fe818c4f99dfebc33beebc0f707040089000000000000000000000000000000000003b0fae4f99ed8c7ca068cc5f6f2819fc80bd398d9cac39f18b987e1dfb73584bc9ddd01808ae5f307040089040700000000040705000000000000000000000000000000049000
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk56 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],53,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 427 0x39a8698a0adcfccf405e39efed3c99dea0b84a4a3d1aab01793bdb7f1f40704008905fcb592bb0103e9c99a97adb7b9be06dab6dbbfdfb8e60c8bcb9a91c8e8178ccaf2f1da30bbfdd7e607040089000000000007baf2a58ae5f3fd0db9bfcfbcf6db19d8eaa1b1b735f593b7a274fbfed50704008900000004f1b694e182e9fef908c8d0f8c7f6f78f0fb983c08ea5d11dc180fabdcc070400897b8999ced3a330bbf0a9efe70b959bd7be8901afac8bc4bacd018a85b6f288ef0506a7c182f4dea1cbf70a9caf838cc4bce711f68fe9b0a3e620a7f1a190d007040089000000000000048beb93a0ff010586ccdaebc69adf8908ede1d7b287b0c50ffbfbe9a2add31ec0f2a4e7df070400890407060004074eb4eee4bd53d797a1bf020dd6eb93c28cc0f01694e6a9abf3e126ee8ecbffdd4687b5acfb070400890000000000000000000044a0ea8acfd7338cb1f4e59d0206de93d0c6e4f1b4f90af4f487b0a1ebc01391afb8e2d3e422bfe293b5ae0704008900000000000dd7f3dfedd5dcc91696c3d2b3a7fa26f192d4eef4468cf0fc860185f69cbf070400890000000000000000000003a800
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk57 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 413 0x1ec5978cf79b2fd1b8e8fd89020396dfdda7dc9ec39d05dda5afb7b18dbb0af8f59fb2b3d716fbd0a0a6c2070400890493c1b4ad0107909ed581add9fe0cecccf599f0f818c5f6a4d7c707040089069aa89ad30108c0b993d4fbe9f40ef4c192d9aef81af0d8ccfcfa0704008914ddc0b5ff010a81999fcd89dffc109beec9f1c5951cb7efbd95f107040089278aadf1f1010bd8c7d989a68aff1283f9aeb0a1fa1d9bbaf5a2ad0704008908acc4d0f7010e9cd9f8f981f0af14bac4fa95cbf91fc69d9dc7e0070400890000000000000000000000000000000000000ba7d7d8f1cb010487dad3a7bcf9ef99078fa2bab3d7cb880ceaecfef6b59e18c2cabef3a90704008904070600040721c498ecd7679fd0a49d020ba8f7f4fbf491c812abd2bf91d5ff2094b5bbede50704008942d5b2e69944a0f4f7b3020d9cbf8eaad8ddd914b28e86d7b780218584f980cc07040089000000000000000018bab7ece1930893bda4a0b10207c5dc83ecb5a18e850bd1a6ccefd6e19c12ed85eaddb9eb21878bfde2f10704008904070600000000000000000000000000039a00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk58 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,1,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk56 (.cons blk57 (.nil)))
      400 589 0x4070002a8cca9bf87fdc6ad0496dadceabda1ab07fdc4a09482a710dfc5e2f9d20704008904070b8bebd289e30103d9a3eca182b8c0f105feead7f4d89ad20ac0caecc7ac8c12f885919dae0704008904070000000000000000000000000000000000000407040703fe85bdb6b70104ccea8595d4f0cec707ba86c5f8fcc8970d88edd5e9949617c7edb0ada0070400890000000000000407000000000000000000000000000001d09cd994e101feabffd7cd018694a3cd8301b4a3ca8fef3c8bee85a50501e9c08ad0ad8990bb03be8bcfc3c4f4d707a887ccd2fbc20feee2f6c7b526a8c183d407040089000291ef98b3f9c9becc048b9b8e93818ca608c9f1c5c7aea212cdedd3d3900704008904070600000000000000000000000000000000000002fe8281a8bb89e7ce05b0da94b3a7e6a80aa3ddf5a6e6d715c8f191b6852ee5dbb4f1070400894ec5b5b4dd45cba7f49f02048c85e6bbe9a1a5fc0796efefa4c1aac00cf8c7f0a4fcf218dce38df6a633f0eb9f9b0704008900000000000000000003aed99a92ace2dd800688bbee9dbcf0fe0bcbb3a8c7cc8c18a8daf2be8034e0ffe2ca0704008904070500040700000005bfeef18482fd8bb709d296cbb9f3d7dd11b0ffa1a28a93219ade8df0e207040089040706000000000000000000000000000000000596ef9d92cab7b5ce098aa59ca7cc93f610afb2f0aac4d81fa392efb8aa41d08682f60704008900000000000c8691dbdb86fbe6159083819fd480268aedfed29a48e194ff9b0198d6b09302cb9cf50704008900000000000000000000000004ca00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk59 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],53,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 451 0x2e3c8b8f6c086d4e7058182cdb1ca819109c8d1b2b4d7eb1489dd93dfe70704008904071298e1d0b9e70104b7b0e5e6f1c5ebdf0797a6c6fcc9e5e10ccbf6b9e8bb9916da80e89dcf07040089040700000000000000000000000000000006bc929383a7fbb00bd4febbc588f216a4a3a3b5c82ee18d95e665b8d0ca07040089000001e8b5b9f9e702d488ad83db05dac6ccd571adb9d6c901a796f39bc305048bfca0d4c1cf90af0796df90f890eed00cf8a9da83ebee18dca9bba3f833eff2a49a0704008901bff4ba82f10104b0d9b9c6eb879cc907d792a9a6a4f5e80decb6d5a2e2fa1aba90c79aa0070400890407060004075ea7d3bf93519186aab1020beea1b9c187feb8139bfbef808cf121d9af8e83d03ce09b9ed20704008900000aa1bfeefcc93de7a9d1c9c3020891f198d3d9bdd4d40cc6e1ba88e4fdf014abae8d89b0c223d4e5f0acb807040089040706000000000000000000000000007dbe83ce8b0185fe9dacd90205d4bfafe9ccb2c4860995eee49683f0cc108aa4b8b4d3f21cfedaf7dd8837b18f94b707040089000befb29aff839789139de6b5baaf9c21dccab0928f3ce680d6dd74938ece070400890000000000000000000003c000
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have blk60 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨47,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 535 0x28a0dabec0952de29694c0870202e0d99ef0c0cc889004fbeccda6e2b69209bee0d6c69fa813f4ffa982c6070400890e87abeda3010696f4ede096d4d80b91efc2a0e2be15a486dc98ab0704008909d48cb3dd0107afd983f3c5978f0cf6d9bd99bfb017a78fa4b58e070400890397c5ddf10108d6e8fbc5ddc5ec0e87e7d1f2ccfd18d3eaa9f2fc070400890ed0cfb89f010a91c687d8a29df30fd184dc86caa919aa97ecd1f2070400890ba69a91f9010caacccdcaf2c2c311deac82a3e6e61bada0b4eed60704008917edcad1ed010f8fefd7c2a98eab13fac6ebc9808b1cd9fbbaacc3070400890000000000000000000000000000000000000000000004d1ed9eebe50103c2d38894e2d8d4d4069696f481ad86ae0b90c6928685b815a1c391a4a9070400890407060004074ab780b29918e7d5bbb30209e8a2fef2b9dcfb0ff3bdc78fa8801bf187febaad070400891ca3aee8f709b6baa2fd020bbbb9b89dd5f98611d786eca7cbb61cd2dc8dbb9c070400891188fcd0e105d8a9c5cb020df9a5bdf792bcd61487ceadf691f01ef7d8babdec0704008900000000000000000000000029ca80a6d59d0dee808cf1df0206c5b4bdd2fab2d68d0a8bb6dbfeb1fae710acb8a0b19ed41cd4f7d6cbe1070400890407060012aca5c6b7fd0108b6b2dcddc99ca3dd0c8ef9ecf5a8cb9012d7ea9780bec41ea3afa3d3ae07040089040706000000000000000000000000000000049400
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk61 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],59,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 728 0x3daaa4bffcb501b3b78f969168efffb5b2ff2cf99284ccdb0efddbac99c90502c3fea2ace088cdae04c88ba6bed386b808dbefb0d98fa912a5bfdff1c0070400891ed4d6a8c70a9c9ce2ed0205d6bdbdd397ad970a9ddb8195fb9513c6919b89b6070400891984ce84b948d4a6ac930206e2e994b7c4e3ac0beff480e1b0d215b48eb7baa80704008936f095f8bd12a5b1fdbf0207fcaaf9c0b18afe0cf599ebe09bd016d2e1f585ca0704008947efeee793388ed5e2b10209a7edaf85de919e0eae8598df9aae17a28bd3eb9b070400894afba3fda518feb6d4b7020baa82b0a4a9c0ae10a5b5e0e2a1df199088f09c8d070400893bdd90cc89549cbcc483020df299938dc4ecb712aabe9becf5971aaedcade7af070400890fcc9dade325adbacfa10210f0a0d4abb7e5e315b1dff19cb7b81c9cd9ca98a207040089000000000000000000000000000000000000000000000000000001a0b8ebdda1208cb7a4ff8b02039dfbcd848ac9928205d5ede29fdab6c50a9ccba6a790f713c3fed4d2ac070400890006e495e795edbcb50bf2a2dd9dc6f415b8b097ed8e28fafeb8fc070400890000040701b0ade9accf01df828bc6a301f6ac9cd38d02a580beece102bcaacff9cb0508e0fbb3d0accbdb0e989fb88dc3aa18f0d396fdad2cedabcbcf07040089000001c0ccf8918bbd67d997cde7f93b9fa7ac969701a38289fc82d376c899dab0f1050681a09fa885af81a009a2a8bcd0a0f9e40f8290fc93ee851aaaa8a3abc40704008913c0ffff97010b91fbb7be81baef119789f5f9eccd1beb87fcd7980704008925c89fa4c1010dc6e9f3d6a0b2bf13bf8496c5b2ec1e87e1b6e7f00704008919feea9fd50110cfbac2f5c7f7d315f7aef087abb31fc5c7ddc8ab0704008900000000000000000000000032f3b6d0ebd93e9b9be983f30207ded08ad9feeffdb00b90dc9592d7c6b1119594a6e3e0b31be7fa81a1c80704008904070600000000000000000000000000000005d500
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk62 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩,⟨47,1,true⟩],59,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 434 0x23a3dd988525be8ab2d70203e5d2af9ba29fd8079fe5fad6bdc60f9aed83c280070400893bb6c3dab313e7c19e910204c7e29cf4b4d9cc089cb6bef7dd920fdacdaddd84070400890883dcf6cd1cb3b4fcef0205b8c69b96a2bad609c5ac9acdcfd31199eeacae910704008906bed8c8a11bf1de988b0206b3f4f4eca597cf0ab0bbe7b996f61299af80e4990704008928929ef3ef0db0dfd1a50207bddfa6cdbae7cc0bc580bbc4c89012d98faaff9e070400893ebf93bfa92ec79cbfe302098d9aecf2b2ce9c0d8be7aaff90d21498b0a9d0aa070400890cfedebadd04aa9fbe9f020b94f7e3a5c1e19b0eddcdc7d2befb1597f0fe86b3070400893be7ac82ff2dd4cfabd5020dc7fbd2dc99eee8119884cfbeadb216d791fcd7c00704008962eaa58719fde48cad020fd5a1e2838ceaa313bbfd9cceb59518d693a5c3d10704008926f9a2d19b26dacc9b890211a2948dbb98f5ff14d3f6c790fdba19d5d3f9f9da070400894794b5bac117dc91e8eb0212d0a4d6eb82ecf015eff2da9db18b1a95b4a494de0704008900000000000000000000000000000000000000000000000000000000000000000000000003af00
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have blk63 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨41,2,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x2e9fb698dd01a2e487c0997ecde9b1f736a1ad95b3128b8f87910550bff9fac18ea4c201aed2aba5fe899e03a5e3eafdc69308fcd6d9e8f6070400890f91a5d5fabd0cf592ba93bf0271dee582fbb6c8e301eed5cbcbbbd2fc0485e589fac0a109e2c1b2ceb8070400890001a1accfebb1a8a4c202b49fe19082c1b80586e8b4dcaf960afba1b7e6da0704008914d4c795c4e906f1c2b1eca30201d7a6c2a79fb5bea1038492fb92bc9fbb05e5c4da88c5980c9481bcfefd0704008900028a8b86eafbf5d5ec03d2c7fdfad7c3df06c9909995888d0cc6f6e9b1de07040089559fd180bef542de9bb3b6d107a7bb80eabf599290cbf29b1ddbb099a6890502d7c8cddab686e9fe04acd59ea7c8ffd407d08997ab8aba0ddfd6eeca80070400890284eef3a9b50103a8f0adbc969f8ace058f9decd6d0c8c608a5d2b1da91880ec5c1c7afc207040089040731b7d5cbf7b11992aacdcddd488381abd8f32fddd6adaf9f5ecead8bbab50505c1ced8e88fa3a0ac07a38fb796cbca960abb91f0b7c087109196f8fac50704008900000000000000000000000000000000000000000000000000000000000003aa00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk64 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk59 (.cons blk60 (.cons blk61 (.cons blk62 (.cons blk63 (.nil))))))
      400 473 0x18c9c297aa87a689bf35a8968bc7dbe1dd0180e182d186c7e902ded4bdd1ebd70893e9cfa6950704008900000001ef9bb2be96b3cf0486fcc291de8d09e5af919ed91ad5b6eae74fb0f3c507040089000005a58eb2e9f5017ce7abaaebf2e2f00285f282e6beddf204b895df839dde0adc97c3d7b90704008904075997a7bcc10101ec9fcbaefbd18bde03a9f4b8c69fe58806add6e89b9c990dabb1fc9ff007040089040705c2a0d6a9e90e8baca9d3a30202f8fed7bfe8b4b5c404e2e8e6f18f9fb308af8394eb95b40f8aeea1faea070400890407040700000000000000000000000000000000000000000000000004073bd4aea6eb13f1ba8cf9020381d2aefda48aa906a99c86a088c00ddbcc84f0f3070400890000000000000000088aa2f1a3df0101da91e3e1bccbb3ab03a0df8cf5b8c3c906eabd889c9a9d0ee995eae4970704008900048eb8dfc1cec38807eddf84e6b6b710beb4c4e9e023e2c2a08d0704008900000000000000000000000000000001cac09191b59cfb920382ef87f3b5f6a806abe4ecf4a5c60de195afc3ea219db199af070400890001edbcb19ec8dc988f03c5d6da9fd3c39507b7fda498b9d91091a7d5838b070400890407060000000000000000000000000000000000000003d600
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk65 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,1,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk58 (.cons blk64 (.nil)))
      400 501 0x11be8bb5a70c8db9919b09b58fff950484bddb8901ac94c9830513818ffbd69cb8cb92299ed2af82d3b38e63ccb682bbc4c3028f9f8dd5d8c606a7b5f38df413d8ddabfe070400890041e0f8ebed9bd48b018ed4bec9b8f08102d8c4e6e8f5fd07aaa8a8ae8315e98fe999448fffb10704008900000000000001b490ee9af16bf182839d01b58eaedbb36ceec2c3df01b68bef9bf5057dbfbcf58290ce9d0287aafbcfe2f2c404bba6fd81d6bf0ae3e0c688e81dadd0bc850704008904070a9ffbe1b2e301028ea6f18ab1aa8ca203e7a7b9eb87e6f007a2fd85b5cdf20fa1c39ea0d807040089040715ee9293acdb23ba8998b9c90203afa9f1faa4ba919305baedfff6dedaf209c9b2eccaf8b511a195ae90870704008904070000000000000000000000000000000000000002a4d8ed9da9c2f9f6048fd6a2d5a8cdb007f08bfdb9f5d110c3ac83868823ed9ca0cb07040089040714d1c0dbe3cf18bdecef96c5020498d1eaa0c2c4c09206e5bef588f8e1fc0bf4cb9fd7c99615bcc6e0e49007040089000000000000000498fffdb4d2ae8bb406e689d894be93c30bf5ceadefa8c415beb38ffeda2986bfa49c07040089000000000000000000000000000000000002f4aee1ffc5c9d7068dadd6839ec30d9f92e898a91ffdf8a785578db9fb0283a58107040089000000000000000003f200
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk66 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨31,2,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 453 0xabfeebfd4ed0dd6bbbac3ef0212cfaa85daf7d5e8ae28b2ce99b3f6cdd261c7c1d7f694dd0289d8c5faabfa0696f2df8fec07040089040705000281cc89f3f9015a88c6e384cee8cc01bcff87f5caddfe039a82a6eff4c207de9ddbbc8d07040089040707d3e7ffedb50101aabeb3d8bbffdec202b3ade69a8ae88404cb98b9d9f9ed09d091dde6d407040089040719f5a18ac2fd11bcd4d0d2ff0202908789cbdbe1f6c803b8e699a1c8c3ef0684f4899d86900af1b4b4d8ae07040089040704071a92b3f186991dc0b6f9a7b30204aedf82a5eaa995a705e1a7ce9fb995a308a4b39bd6f7c60ce3a8b782f6070400890000000000000000000000000000000000000000000000000000000004070001b9cca8c08ce2d39402cecca4fae2deee04ff9d9ad5c49c0abdaab3e1ca07040089040705f5e7d3a8b10102a894e48be2bd8f9503dfede9bbc9d7d006c9b2c599c7a30becf0dff4a9070400890407040700000000000000000000000000000000000000000407040706a7c797d68d0102f0bdf3cbf6ced8fc04d584da89cd92f20896edf98f8adc0edfa5e1c89a07040089040700000000000000000000040700000000000000000000000000000000000003c200
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk67 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk55 (.cons blk65 (.cons blk66 (.nil))))
      400 536 0x36000085040700000000040704070001d68590b286db88d90381f080da9e909f05e198ecaabda30c8af38b97fe07040089040705b4ebca9bbf0102d5c5e8e688d395fd04a9b1f7c982d68607caa9fbdedca00dd5a9b3e7fa070400890407000000000000000000000000000000000000040704070186a1ed98a30103a8f7c1b8f1db88c305b0c082abc8b8db09b79debc790ba1180b5e5fadc070400890000000000000407000000000000000000000000000004070002da88c5aab6a3e19a04dee6d2fefede9408c5f9fac9f2e610a9f8a3bedf22a1b99ea707040089000000000000000004070000000000000000000000000000000000000000000000000407040704070407000000000000000000000000040700000000000000000000000000004e91c298ed3ebfcca9cf0202898bd5959ce8d0aa03fab8d6a4dda1cf08a6d9c5ecc5de1281c2a2b0ed2bc085bd9e0704008900038eb5fdd1a882c7c605cea482f9ad8dc80adc9ece9daa9616bfb9f88b9030e6f9add80704008900000000000000000407000000000000000000000005ede3a2d0a5dfdb0b98b48cd4cfd917bddab7f8ed32f8edb6877b84bdab02cf89b507e5af07040089000004070000000000000000000487fcb7f9abe6d5a807a9b588f5e6b3ca0dfef0ecdf91ee1dadf598d2833fd8e285d0070400890000000004070000000004070500000000000000000000000000000000000000000000000000049500
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk68 : (⟨[⟨3,4,true⟩,⟨7,4,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 419 0xd9abbf9b2970992a9c0accb078ea0a3e9e503868deae499018284cea1b3050ce3e09a8aaa8affdd18b582a6aebda68d339db58ba0bdb06f92a0ddeb9f028cb5dffad607040089000efec1dbabe89686e21cd19c8e83bbc6d83c8af9f7d4f4bc0182adbab7d6be0704008904070600078ecadabf0bed8eae950230a282bcf282db8d5781eb9cd2fbe301a69ea0f3eed202dce9bac6fa07040089040706a1eaa1a597028ba3b5e1dd024d82a4cdab9ba9a77ce4f5d1c7d1b701dae7a7d8d3b6038abc86d480070400890407000000000000000000000000000000000000000001ace9ccbfed0115d3f1e4fbcbcaa3fa27859ad4d5e680b44acaf3f1ffce9e019cc0ecf1a6fa02d3c58ce298070400890034a1aef1e0bafdab5e9bd9f8ac8cbd01b3ffb7a4faad02f9d984e6d006b3b492ff07040089000004070582ec81ad9b07fc96d5df89025fe98db3e787bff2019ba0c9c8cc9fbf02909d888185cb03eae3a2a29d07040089000000000000005ff0df85b1c58f97019bacf9cb94a8cc0290b2e1bbf2b603eb8ab1c2b407aa97d4f90704008900000000000000000000000003a000
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk69 : (⟨[⟨3,4,true⟩,⟨7,4,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 446 0xb8acae5bffce8d790159690e69ad9b8d22cb6eacbfda2b860b1c4c5b0a001e8e4a7f9cd07040089000cffc588b0a6cad19918ea8dbfe2818ec3348ce7eedcac9f7183f783ddfd070400890407060001a9dedfbbdc83029b8cea90dc810213a6dcb3f9e8f6e3c222e6a197acdfb5d042bdd0cb96b892018bc0a2e797f80704008901c8b9f6e1b10129ed86b2f5d8a8854bb9e3efd0c8cf019092d7d1b8b602aebc98b5a907040089000004070584acc3e1d90683cad695f30242e4b3fddf9c8fd86c9acac0b2cad601bdddf9ef94a002d6878ffeb607040089040704070000000000000000000000000000000000000000000001c4eab1c4c30112e3f7fbe4d0df82c121ededf4e68c93e740d7ce94d0b5dd0187ddcdfd8fc102a6bbf2f7c307040089002da9b4cd86a8b7a251daf0ee87e3f0019c8d92eb8cf202c7c7d3cbd805c6d1d880070400890000040705f5bdfde69504d8bfb1d68702538be88f90ecfb960186d0daf6bef9b301ec88a197d48203a9cab1819007040089040700000000000000000000005393effe8cfaa1db0186dde2e7ee8daa01ec9f94daf7ad03a9f3d681cf06add5abf40704008900000000000000000000000003bb00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk70 : (⟨[⟨3,4,true⟩,⟨7,4,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 453 0x20a4a59ac513e09fdce11eaff69aaf11ebf0dccb1cbbc79a990514a7db99c6a9baf22acf919aaad2df5cbaef8bc8f801dfa6a9a390070400890dfca5d5df1488a9ccf3178eabc8bd1d9aafbfd120a0b1bb9b051ce7ebdb93e2beb23785b6ed98b2c573bfece79c8601fac9b7fe9f07040089029ed2c6e28ee306cdaafde8aea70591bdf08a87c90299e3d4cdba8d5df6c6ef93af0511ddcbf9f78296afa81ffbd4d2e6e5a2ee3d88f3eeb780bb018092d7ebf5ba070400890299f89e95fd04a0aad5a9ff0226b8fbddfeadd6f845a7cd85b1a8ea0184b4ddd8cef00295ecc6d9ae07040089000001e89cdae8ff974db49ea2ffdd0216d3f5bbc4bf8fa3f427dce4e1b09ac1a747cef8addff6850188e8faf9e58607040089002fc1dc95a2b1928f53a7eba08496fe019698f99edab4029ef8a0f7de070400890000019cdfa59ef90ac1a0dada8506978e82a5cb0fbbcfb7e0d70b91bcdfac9d053daccda2ced6c19963b39aaeaebb8c01aea597b6feff02ba9bafd2ed0704008904074bf5b3c2f2f7015ef8deceb9a9aafd0188c68cb1c5bfda01d2ca9697fc8a0704008904070000000000000000000004070000000000000000000000000000000000000000000003c200
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk71 : (⟨[⟨3,4,true⟩,⟨7,4,true⟩,⟨31,1,true⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk68 (.cons blk69 (.cons blk70 (.nil))))
      400 404 0x3ccd4baeb988f97dd07e7b2f2d0d784d712edd1ee99e5bb33ada8bcbba50198ef8aaaff03dd9fbca70704008909ebe698d3a93a9ce590f5068c8ca2e1fb07859786d1e702acb2acf0cd050499b784a0b8fdc5af098df9c892a996e815fff0baa7b5c03bf4e3a49f8401b2abfdeee607040089000d8be29196f4ecd91cb3c7f199ec8b44cc9cd9ec9f01bae88ce78104ac8c9a9307040089000017fff5f3cd01a9bb8de3cf0206c4c4bcc0f8ebbded0ddbad87ae85fad41de09caa808cef47ed9badf1d801c3d7ddc995070400890000000000000000000000000000440100850014b0cc81b4b4aad12ae1e2d2d8fec55ce3a6a49c8f01e087fbed9304e29b92cd0e98b8f70704008900004301008500000000410100850017c998ab8af2e78fce2abfb8bfa0a1f3c05197e2b09f89a201aaadd6e9b6ce02f1cb9dfed4070400890407050004070000000000000000000000000054b3babec8e1d5800193ff868f838bca028ae6ecb0dc8003fddbb4a7bd08adc899dd1290b4b307040089000000000000000000000000000000000000039100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk72 : (⟨[⟨3,4,true⟩,⟨7,4,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk71 (.nil))
      400 438 0x49010085040747010085460100850407000000000000000000000000000000000000000004074301008504070000000000000000000043010085001886fdfd9accffd732bce8efd38cc36dc0d8d682a90288bbd1a98505d09fd7fb10dfff8107040089000041010085000f8b9cb0cd88dcd7cd1ce9bfe2cad1cfc53cbdf2f6ddd59201839bfdd6999b02bcf3f0dc94070400890b9eadcaa709d288baa308ebf5f2a1032adbc4ffcfcdb0c251cdb9a7b2e9da01ab9ea8c1f0ed02f3bfcd86940704008902a5e0f8fdcd0138ffb591d7b2acd566e0a68decf0a701c4a6e3c6b3a0039bf585ace80704008949ffa0db8f07a199eeffab02b5ddfaaab90346b890d4aed88eb17bc18db6ffb9fb01ded4f5facad103a9b1c2e4ae07040089000000000000000000000000003dd9b499e9c2aabf6f9dcaa3ded78501d4c093d1d3ad03bdf3ddd59a07c7b1a8b307040089000000000000000000000407000000000000000000000000000000003d010085002984d8d18abe8afb4eb2ffa6aee3b901a4c184e9d7cd02e4f388a6a706ddf8f4cb12abb69536cbcf0704008900000407000000000000000000000000000000000000000003b300
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk73 : (⟨[⟨3,4,true⟩,⟨7,1,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk36 (.cons blk39 (.cons blk41 (.cons blk53 (.cons blk67 (.cons blk72 (.nil)))))))
      400 746 0x390100853200008504070407040704070002a4ffac83b4efefbf04909bd4e3f393c507f190c6a2998810c5c299dee307040089040704818a93e09f0103d3c59dbaa288f2e205f5c4b69aadbdac0ab0a3e7e889c612dad2cbb0e007040089040704070000000000000000000000000000000000000000040704070df3c7f99e830104c5dad6e6bfafe4a807aec1f4aaf6f1810cf4d0bfdb86e017a3b1c9b2c2070400890407000000000000000000000407000000000000000000000000000000000000000000000407040704070004a2a6f2e0f8f191ed07bdf3c5db8aa8bc0dbef6958ec8ca19e39993a98d368af3dcf307040089000000000000000004070000000000000000000000000000000000000000040704070407000000000000000000000000000000029fa58e96a1e8b9db04a4ed8ddaa5edd908ffd8adc5eeed13c2cac4b8872f92a7f7ab0180b1efb502fe97af0704008904070000000000000000000000000000000000000000005fc7eaa188f388f701c8c2e5a1dc8ee303b383f1b1a589089ad1eb98e516ada8b49b42c5b3e10704008900000007a293dce590870f9fe69f84b3218ab4cbf94ff2c09501d9caeb0587d1070400890000008400000000000000000000005bee9bf485d2a4e501c0e0fddaa99be903a297e9d5a7bb07f1fadfe68f15bec3b3913ffbcec307040089000000000002bde3a8d09ae491059ae7be95b6850ba6d1a9cacf1ba5e1b1d34aaaf68d01dda3b7070400890000000000000070e1c6a58edda3fd01eccee5aa9adae10481aaf884e5a309d7e0ba86d71ab0ace7c94ec2c3eb0704008905c8de8c8b010182b4c8bbb689bca50291d38389a3e9ec04d1d6eabb97b70b99e583c480070400890000000004074b8dc3c8d934debe86f3020383e1b284c79dfe06add4e0ccdad40de59debcdb421a79a9791070400890000000000000000000000000008c9c997b4facd11ff8cfcd5f12784c7c4d35ea394c70280dfd905fc9b070400890000000000000000000000000000000005e700
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk74 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨31,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 569 0x2a0b9f8fdd9bf82f504dda3c7a79eb4b90aa192c8a187ab18e3afa082bf43bcf5e4e101c8edf3b3070400890002becaffa2d8f5dfdf059cc184e1fdddeb0baaa9a6c5b1a11baed5a0da9d4ac396bde30704008915dfd498a6a10102ec9ea181c8c491b305fca6a7f2c088cf0cfa92848e8d8d1fa4c8c3f1d9070400890007df8486cb8ac2ad109fc5ada5f8d1239fc698c0f3558fe8a7e707040089000013a5dd879a890104c6bcc7e6cfd8adbd08d8e4b58ec880cf129f82fc85b09b27c9e888e2b1070400890407060000840000000000000000000021d7e2918b01049c99cff1ca96facb0888838d949b8ba910f5c7c7d6bcfd24da94dee0b758d2c0ca9b07040089000bbde1fcaed3889515f7f4bdeaa8972e848181df8363eed4d1e901f197aac507040089000000000000000000000015f7d982e384a52e83c7b1f1a963edd7cffb01f194fccf0590e4d10fa38307040089000000049ddec6b49c84f3aa088afba8f385e6f010fbdcffe4e8b424e7c5b5e3a658f2e8eeba0704008900000000000c83acc6a7d1ad9816fcec84b4e5ea309af9e3beb668cbe9e98c01fccceec805aff7ae0704008900000005878bd09d8ce6abc209d49dedaa9ca2f814a2888b97c5dc2bfbe693f69e6a97d4f3d20704008932cfe98198f90105f8a1b68ff287a0880bacb89afdf0e9ba17e7deef96eac633d4869ccbbc07040089040706000000000000000025bad8e9c7b0e247c881c9d4d8019695819abc02c5e3e8be0692e4f20704008900000000000000000000000004b600
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk75 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨41,2,true⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 449 0x1ccc9dcec94d6aa9703bbe9dae492e8e508aff0e7a9b4d116e795a1c7ef0704008930e29edca30104fbc7d2d79ff1d50ae2ebdab6e3bf1a82848fc3830704008943c0eddcd90106b4ef9fe79fe59f0dbabdafedd1ab1d98f3e5d3e10704008920e5e2eef7010889d5c0f9f7d6f90fb6e2b3bef5e320afe3bbe4bf0704008927f5b097f10109dabff7d699a9dd11bffff0fec6eb21b7b3adea89070400892f80bfe38f010bcabdbcbdac94c914a7b5b79993c124cea383fae70704008946c1e79fab010dd0ffcd9de7b18d168bab8dabb7d326ddc2e885fb070400891fb2fcfe85010ff6a8af9184a7b118c7b6c5cd94bb27e592da8bc507040089000000000000000000000000000000000000000000000000000004070006dbb4cbd88cd0f30e8bada79bbe8f1ec8ae9cd5cd49e8dca8990704008900000be49d9a83870103f98fd996a1c8a3e307c581aaaead82b10fe8f8a6c3f1a522a98bc088af070400890407060013aa99eda8a70105ee95e1ebb5f7ac8f0ac8b5d4b8d2e7a91497dcfb8ecdf32aadcbbaff8f07040089000cdac1d2c1efcfcd16f4a782ddc1fb2be281f9e0b95beb8698cd070400890000000000000000000000000000000003be00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk76 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk75 (.nil))
      400 434 0x1b9c2cabea0b3f6dd0392be818787b1d707cc84ece7febb14d7a0a2f2a53dc898cfff070400890000000e8deeb2c2938d1ecde6e9a0e749f5eed58b01c9a8bdd504d7a28f0704008900000407000785baa4e8cae3ab0ee3ca85f4d1a72087e1dd8c954db6fcf6c101d2efcbff0704008900000002fab3b7d7b98e90b1069a8381b7bf97a50dbad0a5e99aaf20c0a7adbab307040089040700000015f3f2cca1c1912dfbcad8d78563dcb19dcf01f0eb98d30704008900006eefcdf7e5010ceffecad596f2e118ccb2e4ced5db33cebcb3d3976ffcd7d3e50704008904070600040706000008e8918095ab8ec0f70ff1e8c8b4f1e4811eadc09089abbb3fd997ac9bf70704008948a690d8a90113e4d99682e1818523d5fec0f8ad8344938ac2e09107040089000000000029bac4c4cdfbcf4adedb8ddbe9018ee4d9ffb302abcf8ecf07040089000000000000000000000000000000000004b1a2edf0a9b3a8b908b0a483cb9086a311ca84a0dabeff2691b6e5aa9d5c8d8dfea907040089040700000020beea98828f993e899d81f8c301829ff9de9f029ac9d3fd05aab989070400890000000000000000000003af00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk77 : (⟨[⟨3,5,true⟩,⟨7,1,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk74 (.cons blk76 (.nil)))
      400 658 0x3100008504070001a588d49e8cb6c5e502daafc5ded0d0e905efb9cbaef6bb0e96e9a2d98f26cebfb09172f8c5c307040089000299efae97f4e9f1a2049abfddfc81ca9808e9fb9fb4bdfc1393b8f89afe2ea0bc9db20704008900000000000000000000000000000000000387b5cd8fd5ccdb06d19780a1ff811082ecd7cadd2bd1a5a2930181f1fdd90395c1b10afadd07040089000000019790e5b38f959bc502c7f0aeb6bfa38f0697edc788b89310ecc5ccb7cd3293bda7f7070400890001ead2efd2fd9aa4a903ecafffa1c3c9fd08ac9a82deb7b71493e7f3a59b0704008904070003bc8b95a9a4d5e5b706a0cde992c5dbc10bf9c2c3929dfb1989bdfa80b7070400890000000000000000000000000002dc86c582dbbf97f10598f7bd96b0da8b0af3a2c9e7cf8717d383b5e9b5398ec786e107040089000000000000000000000003eff2e6f9bdad8108b3ec86b2f88314a6a1f7a6b737a49093e901a4c7e8cb0481e093070400890000000000000000000000000000000295a5d7f9a7fd8fff04c5eec79e84938b09eeacccb8bd8117e8d8b1aefd40eee8c58301c18bae9907040089000000000007bf9fd69affcdf30fdcecb6ffff8f228eedb488cd52b2aeef9901e0b282a7059bfa85070400890000000000000002d4b1c7fee6e0dfc705caa0d3f58c89f30c8dc981fe84b91d9eadf6a6d54fcffaacab01ed82ec91070400890002f888b0ebcbc888f506958fbecef0b2b90daffef293a1ab20a6cfb7f4bf57fc9f92e107040089040700099291c09ff3d4af1397af9be6cefb29cef3ba92d164c0fca28d0704008900000084000000000000000000000019f196fefc9bd736a89fbad8c375eaeba6a9029ccabd85068783fb128381070400890000000000000000000000000000058f00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk78 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨37,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 511 0x458bdad7a30103bf90dfb7dc87d4ff07aa9ef8c2c7bc8b0ff3c0facfa88126b3f8d3cdfd68cc8cd683070400890005b5e8bd91bf80ccf70aadbffac3e7968d15ddb0968c97b12f929688f19371ed8c9f87070400890407000b96c49ea68ac9faab13ccaabfd2c7939323aa888de4948543bf959c9ee7018dd08afa930704008900000000000000000000000000000407040004070407040700000000000000000000000004070407040706000b89edc6fcef010ba9a8998edc90a2a014b4ecc2f4d6e1de26ffdae58aecac51eab482a3a00704008904070600040713ecd5aea3011eabcca1b8a18f903599cbedbde9a85ff4b9b6fa9601b79dc1e394070400890000040728f3e0f2dd012796a4f39c8ad6e23fbcb5a79ef5d46fa5c6d6abcc01c8d28fd1d2070400890000000000000000000000000000000000000407040705007781a1c8e101c0cbc2b9cb0210e8bc90b99587eeae1dbe98e2fce486d635949783c7dbf865c783eff08a01d58cd3d5d60704008904072eed93f8f70125dfd7c7a9ecbdf44297ff9cd0b1ec77a9ba8bf9b201e3fb91afc807040089000000000000000000000000000000000000000004070407040705004de9be89a50112a6f3c79af687b3f2208c8d9ff78caffa39ee94a3f794b46ec58a8baa9e01e7f9efb2fa070400890407050000000000000000000000000000000000000003fc00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk79 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨31,1,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 443 0x4e895d7eebae2a388099994b59dc4aaba13a68dbb9ebfc629eeefd2fabc658e97a6b80293aee5be0704008933e9a4b7810105c0cff6d2fea7dd840ac292fbc0f7858e1688da93f9c7aa2ff096849da873d08ec8f407040089000efd95a7e89ddab21cced2df95bac83c85c6e795ec0182a1df84ce02baccd4c207040089000004070407050001a1a9bdbfc9010e9f98fe8c88a0d3f418fceaf7b2fb97ec2d83a7c59ce3b25682c089fdc801b4c08094ec07040089001ef18281fbfcade63693a8adc4aace61cff29c80c001bac0dff8a20387add1ce0704008900000013d8f79cb0dbb2fabe1ff4c683eddbb0b837f9f98581a09064efd6cdc4ee01c0db8adadc0704008904070500000000000000000000000000000000000407000cadba89aa80cfefec15d4faef85a2b4a4278791e5848bba4acecc81fca0019cc8cbc9a4070400890407000000000000000000000017c4a1d1e481dfde2ab6c7bb8cd2b05186e691b0f201aa8a88d6de02f0fdfd8406fb90e0070400890000000f88dca8ccfc88e1841ab5ef82e7b2fbfc2fd0f1cefd8ea25affe4c2e99801bef9a0c8fc039ea18bfe07040089040704000000000000000000000003b800
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk80 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 554 0x2e8aba4aacef1f6bb05f48fa4afbac2f70ce8b2c1f1e7851ef9dacd81f154a5aabecf0704008904070008dfd9f0c3d1fac112adc4ff81abf527e9a784ae9f6096bcbae30704008900000407040706001aefc1e79bd50107d1c58cdf8fcfb5f50de2a9d2bbdba1931aa6eaa78ce9c13798e9c7c6f5070400890010c7c2c5e0d2ac9f1ded8dcd8a969939848387e5c377d68acf9f0704008900000009e18484d890f3c3f1118e8acaecf8e8a91eeca8dbd6b7bf3af7878ce0a5070400890407060004075b93a8c6af011ab69fdca382bed72ae88cc1a0b7e94b88f8909ce10187ab9487c70704008900000fc09f83dcdd011291868a81ebbead811bfbb99793e6c4ab2da7ce88ad85d54fb996f4abed0704008904070600040747ecbc9ba30136a2bb99b2bdfdc147cebbd2aaeee166ff9dd89b89019eeae29c83070400890000000000000000000000000000000000000000000000000000000000000407000cfecdfb85d1ebc918e8a9faad94d334898ab38cef70fbeb95ed0290e9efb90704008900000407040705005ef88485c7010cad95ec93f2899de715d4bbac8deb8aef27869fa2b9b2c94accf19dc1d3019cc580bdef07040089001ae4a2e1db9d89d52efb9bd1f48fed54d58fc9dfdb01a1dfe0cfd902d3b3f8ed07040089000000118aa5e4cde1eec1fd1bd6ad82cdb280e330c39fccbac68b57bddee9b1cd01a790d9b9ff0704008904070500040700000000000000000000000000000000000000000000000004a700
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk81 : (⟨[⟨3,5,true⟩,⟨7,3,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk78 (.cons blk79 (.cons blk80 (.nil))))
      400 468 0x19ceffcf3bda78fcb02d4abab96ddf9d106b5f9c8f0eeed11bec09898833487b98fa901a2c2fa8104b29eed07040089040722d0c884ff0101e7bfcd92ecfaa4c503f69dc1b3dfae8f09bcf7c9b6f79319e7a7d8a8cd4ce98dfaf7070400890407050000000000000019b6bfd9910102fad981aadfd7f69d069ad1ede8b1da810dbbfbad94af8320c3c4bce1b758cafec8e9070400890004cbd1dba3beb3938508e2d3c1be88b3e712b3ddb3b0b39327f6de94ac9960b6f4a7b50704008904070009bbd6bef2d7a680e110cccac0d8eefe991df69de0e6c2cf3995bae186d577fad5c39907040089040700000000000000000000000000000000040704000000000000000000000004070000000000069fff9effbfce86e90bf8acb3c9c5f8b3198782f8e7fbcf36adcdfdb68d0183a3a496d9070400890407000cf1b1fdd9bdedf3f516cc8abecc9fa88d28ddf2bae1e5bb4de8efd7b6f901a3a5c0b18d070400890000000000000000000000000009e8b88680b1e9ecfd11d990a7d5b7c9cb21e7b496a590a946f8bb8fa5fd0199f3fe8bb702f3d9a99b070400890000000000000407030004070000000004070000000004070407050000000000000000000000000000000000000000000000000003d100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk82 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],39,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x28efba1ffc9010cd5d9e2cbeaeeee931bbea29ba8eead9942b0f9a2cac4b501b4e4cfdbbacb049a93dbb6f107040089040705000013dca2fdee91c1dbcd29b0eafdcdf6caf159e3b8aef0d3d301d8e8f4e7c7c704cebeb39cd9070400890580f58be5013da3dac3eeead9f70180caf6cfbab3e30296fbc0a1c48905a1dcfe9be50704008904070073ffd3cd9cad968901d18fcce794bbdf038fc28d80a78506c6aa978b8907040089040702a7abbbd3990101b98daccab0d8d79102abf59cbe97e78f048df0ce80a9d707b488a7d5a1070400890407040703bcc186cd850102fc95c0818cdceef703f5d58ec3b787d705d1bfb8ecbdef08d8d5c0c4c507040089000000000000000000000000000000000000000000000000000000000000005aff8ad2a58a91af01adeb92b685f0f502ece2f6b2bab90697afc8b9ab0ef79eacbf0704008904070001bbd096a7e8abcc8302c8fec6d7acb7ab04d18dcee096ad08ed8cd1d69f12c9d396ab070400890407040700000000000000000000000000000000000000000000000000000000039000
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk83 : (⟨[⟨3,5,true⟩,⟨7,4,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk82 (.nil))
      400 490 0x8cb80b1ceb4eab99912d0a3c6e0ad98db2cfea0ddcbdc8f7ac287b88a8102ecd9bceba308f2c9a4eb1ee2ec8f070400890407000039000085040704000068f6b0abd08eb9ac01c8ba84bcb5dac603a4cfe7e7d9c20790c581e0f0119bef909c0704008904070001d8aca2b1af8bd19802fbaca7a09abaf005abf290d6f48e0a9ac5839abc15b5cbcbf007040089040700000000000000000000000000000001a4eea8e192c8aee002a99bcef1ebb19e04b7e8abdda6ec09a7bdc8efe01498f49bea30e2e5ee070400890407000000000000000000000000000000000000000004070fddfae6f70117a4b7a1ed97acbe8130ee82d3d08fb5b56a8085e0e8b2df0280808df3bda305b998e79cbd109baf86c707040089040704000407040701c8cf9daa850101d4c5ccefbdde92be02f4d6fca294c9e6059fefdcb6afe80a83c9fcfeda0704008926aed2d4fb010292b6b88d9df5cffc03bcd1dcc2e7c89a068bd1f6b2c1e20afdc696ac8c07040089000000000000000000000000000004070188f7d2a491010288b7a9da85eba3fa03cfd4de958fbfc206c3f2f3d6e0ac0cbcf896a7c607040089000000000000000000000000000004070407000000000000000000000000000000000000000004070407000000000000000000000000000000000000000003e700
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk84 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨41,2,false⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 429 0x6e390a593cba2f0ef0e9bc5edb7e5a5bb1eebbeccf0ae914abdc7bebfcd01caebddf6b304dbe7b2a90704008963b4d0e7af039af2c88de50207bdd490fba0ced2bf0fd9c1a9f1eca7882287cee7f2d38552a0f186ff8c01e082b3f2a70704008917cccdfcf716b5a2e8ab15e9cd9e8514d2a289b91486ccbf930517a2eefacef5b4f230eadeaba1b39569f8f5f1b0c401ffeef3d2fc070400895891b48d9683010dd6e8f297a0f5f0c71a90ecd89d92f9fd36ead9c9f5e8e176fb81a0afa307040089002181a198c29ea1a23f8891c7d6b5f70184aaa0d3a0a6029f8bb3a7c50704008900001dc1e3f5fb20cbc69cdf2290b7b091259a99d6f526df8aeaa7052c85cf8fc58582c44fb3cbf7fad4da0197d981e5969c02bea7f2fc8e07040089000000000000000000000000000003c987f7e39302bcb6dce29701f68e8fa1d969bcf4a0dd2394a6e09f050cd7ea91f6ddbff7cc189e9eeaecb0dbc232edcfb284ffac6eaac8b8beec028abbaa8fcf07040089000ef1ea97d8a4cebbfb1cb8feb8dc9fdeb93bd88dc2c7eecd0181bf92bdfba70704008904070600000000000000000000000000000003aa00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk85 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 474 0x18ff0cd9e9a9f018099fdcdb3b50208f1b3d0e0dcfd9efe12d2d7add3ae8f9128b9f1cb96bcf861d98b8a8ae007040089040700000d87fea8e30dd38db8a10244bc80cf8e9efa018fd685bf97c402b7d985b4b40704008907f9fd918d07a69bb0af02569be9e38fd2a301a4dbafaaa1d202d9d0c1def50704008909889296eb0ca8bedcf90267d1ac9cfc8bf701baeafecdbbcd02e4f8ab97e00704008906b0c2a2950bb5f9b687027bd3a9b0d6dcea01d8e882b5e5940386efe7c2a20704008906cdf6b48906eceebc83020191c5f680bcf2b001ebe998a7d482039dbfbab3f80704008900000000000000000000000000000000000000000010838ecefae2f4879d1ecec5fa98b3b3d0409ec386d8fccb018baed98882860704008901ebd3ae87f70126d9c8aba4fba8b349f7c3c1c0f1a1019b91f2b1a9d502d0c9c48bbf070400890000005db2bd8e87c3cc01b2b6b3e5aee602f6b39aebdc06aca0ffcc07040089000014dbeedaacbd05898d8a8cf909a6c8bfe19711e1bfab89d315fefae0ddf10539bcd1a488b0e0fa67ced59ee284f401c5f9d0d9abfa039fafbea8c40704008908e0e5f99f0ec4e8e8b5020180f9e2bff997c601e8bcf0d6b89403bc90fbc7bb07040089000000000000000000000000000003d700
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk86 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk85 (.nil))
      400 436 0x78ea9b6f8bfcfaaf40ef697fde3d59e8220b091a8deddde4e98bd92d8d301d4f990deb607040089040733edc7d5fd011692b7f1f2d087ec2ebbd5e6cced9764e7b5e7a2aa01f3bafd8f8a070400890000000d81f9dde59a86b7e118eedb98b7e5acdb3496bda0b1f6977198f3c48ce5070400890407060001a1d0c9b6c3eb35f098bcebf90213aa929786b780f6ce22ecb6b4afd2f8cc42c9b4aec7f6a3018bd8fed58ebc070400894c85f4daa90129f4b58a8c9ef0aa4bc787ad9f8ac40190ac86b485ea02aef1b5a7f407040089000000000000000000000000000000000000000004bbabb7e8b503a7f0dfe2e7020d9794facc87e6d4f219979ebea2c0c9e734ebc288fae1d672d1b286b5d50294edcfe8e6070400890023f2de89ee85d4b744ca8092eb88ec018ff3b4e2a3e102b898e18fde05f1fd809e070400890000002a9097a9b0f3b9f750bdbde0a0a58d01a8f09cedd2b102eeb09bf293070400890407060004070600038cf3a0d69d06f0acacdcdf023ec7fb8ab7b6e08570e4f1dcdcdbb701d7bcf5f5f5ec03c492dc94e107040089040704070700000000000000000000000000000000000000000003b100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk87 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk86 (.nil))
      400 610 0x3c6a5a3dd8fcfc2df07d9caaf91cfb9bd12cca2d9d8b8c932d2b8b096f70196e0c8c7f507040089088de682defd0999d2c9e5b9058ad2f6a0d70696bfbda7930287bfe9e2b10505a2a3edf0bbe9a8c20b86f181ebffd0ac17fdc9e5d0a1ec39f5a8c7c6cf019dddbadba807040089040737c490b5a8c7010bad84eeceff8ce3a314bbc7ef8ae6f8a9278cc4c383b9925285a8fbedff07040089000000000000000000000000000000000000000bd2dcb8c8978d9319a28dfcf19a993d82d6f19db501a697d1b1cb03eed89bf10c88b2c90704008900000004add4e8b8b09a94a709b9ec89d18ba59516e9f1d8bccbc13e95bde686ff01b987b2808d070400890192e9cbf693c36981f7aca8c10204e6f4d2dd8298fcfa0ab685deeed799f61995ec86f5c8f144c6b195c8a60704008904beccebf9a50481a5fc89c109d1afc4edcf099488d4fdeb0386d89ca9f9050ea4b395acb49bfd1efed9a7e6ecf24aebf9c0dde201cbea89c682070400890000040701a1e2cda98501ebf5bcedd70214979beab8bbd7b22aacc2e5d2e8985befe3ace5c001ddf0fc81ed07040089000003d0b7db80ad010beea6f9f5dbb0ffb916d4d287bebfe3a32fc6cbd4fadfff6794e7b3fd9d07040089001cd09282a2acf2e736d89391dabafc72e0eba7a0b101f8fba7dbce07040089000007c6f7b3b517cdabdf910ec8cecfff1ecf82fbdb15caa5ecc905269982a0b8e4a3c044ee80babedaca0183c6d8e0bacd029485d3b5ae0704008900000000000000000000000000000000002ab4a9a8dc91b75c80d9d1eac501de99ebe7b104dd92d18f0e89aebd07040089000000000000000004df00
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk88 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨31,2,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 625 0x40702aa849cad8563ac89b9d70203a6c6ddd19db4e2e30794dcdaa9dc81ce11a5fceff0ea9e2f8dc6bbcbde018c9cb6fbe007040089040705004ec7aaed95010591d8e0bcb9ca93a10ae489fce5d5939217b288cfe9ca8338befaa1b1d20199ece899c10704008904073cad80e3a1010ffdbff59ef0b4e821c49980c0e5c348dff0e99dee01afd9899dbe0704008900000009b2a0aeb9d49ccadd11f8ebd6eaaabaaf25d3ccfbb9acfb51d88ae2ccd1070400890407060044bff0ada5e716ead08f8ccd020df9bfd1d2bff5faba1992f6aad09cda803085cb92b28cdf64e886ccaea80704008918edb6c9bd011e9fa6cfb8fcf5ee36c39fe293e4e06895beccdb9e01dacabc81b80704008900000000000000000000000000000000040704070407060053f288e0ccc3010f97cb8fb6ec99e3b81baff79a81c388c634a689f8b0e1c06ddecbb5a182070400890020f688abd5bec5e93bad9886ceb3b371b283f5dac001edf7d5eec507040089000000000000000000000000008400000000000000000000000038eccf929b12f9c586890205b38fc6afb7daabab0baa9cb7aaf0d8e418ca9fa7e3c4d93baebd90af9001a1d5dcf8e30704008932b6fac2e70108b0acebf3b2e7f9931080d5d5e48d81e021caecb68ce6e548eea7fbf0aa01affbf6a1ba0704008900000000000004070400000998c6c8e2f7b8a49a11c7ded9addcc59b24ecc8e7c8ee934ff8c796f6f501c188cba6af070400890000000003dbdbfcb0eb019ec9a9baf9020a85e19cf698defbe21398b098d89ffdf628a2aec8e59fab57aeaccfe8c801d2feb6d1c907040089040704070600000000000000000000000000000000000000000004ee00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk89 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk84 (.cons blk87 (.cons blk88 (.nil))))
      400 530 0x2aedae7de8cc1f7d20590dcf09ecaf0ce0cb286f9aabc8321dfbbe2f98664b9f9afb402b9cdf1be070400890003f09bbf8381c0f9bf08919eb4c189bacb11d2fab0eabbc12acfcbe583bd7489e498c302d9c3e8d90704008902e0c6fc8a9b75c2a9ae890206cfa5ffddcc9df8c90cd2dbd9a3c3a7f41ac4d3a6ad95c439c980d39aa6018b84ebead4070400890000000000000000000000000000000000000041f8a8f4dce0ff018aaeeaeab88b02ac97c0dc8105d4fcb1fd0fb6b2832df59907040089000003be9aae94b304d9a1b6dc91020cdcbaefd0c4dbc7f318a78b9bf9b190a0338097c591cbda6ed2ebbd85c2028b9ccc82b5070400890000000035fd8e82bf11ff84d695020df5ced8d28bdbe0e61acbd7a5c38598a237e693c086b0c77986ebb280dc02a4adbfde8d070400890407040706000000000000000000000000000295a9e5cafb04f983bbeea9020f9992f3bdb3ea95841d848d97ebe18dcb3cf5dcdbffbf890184958cb487bd02bf98b1a4a2070400894fa8ab8cb5d30111ed9eae85fb8298b2228de9e1c2e5a4c847c989feffc7ec019ba2f0e5face07040089002b8afabeb4c9ecba52a884e0a7a7dd01acdcb3f8a08302f6dbffef8b0704008900000000000000000030c9e08ae7e2d9e45ce6d885afa9ae01c2dde2db80ca03a6bc9ff588070400890407060004070600000000000000000000000000000000000000000000000000048f00
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk90 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 408 0x40704070407060009f786dedcef0104eb8885e39e8f9abe08dc87a5ba8ed1b410d495c9bbb8c322fa87bff6ab07040089000abea0aeb9bbeec212f3eb82ceaec4248efc9bf5914be4d4b28b070400890000000696fddef3a3ccafea0aeaf6e3e2d6fba613c4b0a3d2acf425a8ebc297c00704008921cb9bffa3010cfaebde8bdfccb716dcd3d9caf9f828fbe2cec9de4ea1f9c3ef07040089000004072deb98b4bb01119dbe8ee6bccea31bf5b8f2dbc08b30f9e281a0ac0704008900000000000000000000000000000000000000000000040750f8d5f1c1010683a29c8b8dffd88a0ac8adfcd2cd92d213868794ffa49c24b1e3d48696070400890000000000000407050049fabcaae901c3a3d6ddb1018db79fdbdf030797ab85c7acd8a3970ccbfea9a79880b116da8f80c6d2eb2baffe8cc28c5b8288ccc4070400890007d888ebc1dfbded800dbdbeebee82cce618a6dfa28084cc2eb6f585ddcb0704008908cda3cbfd0110d181dfa3f9e4bd1d9588a8e98fa734ca84978ec5070400890000000000000000000000000000000000000000039500
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk91 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨37,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk90 (.nil))
      400 524 0x88091e1f0a70101c7d5a5f9f8eb98a003a2fcb6bad1bfa5078cfab587f1ea11939bc8ccfa0704008904071e8fc2f4eb0102f9f69a8fd8cfdeca05a9a9eacb94fa880a95d1ea9992fa15aba7c1bb800704008919fcdbcfdf8d1ad39fedb9f70203d38899eff995afa506b2fb8c86f5e2e40bc4b887a7c29e1684d495cdac070400892a868db2edd321dff5b284e10204db86d2ee94d398bb07d18cb280a1baca0db1a28080bacd1890da9284af07040089040700000000000000000000000000000000000000000000040700039bb3c4fd9fb6cbcf05e5d7c0eeb586b50b88f9a9e29cd8179da2a18af30704008909adc98f81d10103fcb89490ef9a9cc406fbc193c2b39ad10cc79d8fade5a317fec38c92d20704008909dd948cf9af010590bbffe59782c9f208a7d2d0d6958c9c0ec982edf2a1b61aa2a5cda9f007040089000000000000000000000000000004071cf2e3e1ed0104e2ffae8fac9585f608afaadbb1d9db990f8bb5c8e883831ce9eff2a2b03cbed7f3f5070400890000000000000000000000000000040704000002c592ee998fa594c204ed96d4b7d0e5bb0a97ba858df4fd168beab2918935adbda9a407040089040700059eb0d5b4d8abe4e70997bb849da1f58110c7928b9da99b1fd0c18fdc9c42af9dd1940704008900000000000000000000000000000000040704070407050000840000000000000000000000000000048900
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk92 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 519 0x60fe96a18349a6eac6c10202acfb8acb86efec9e04befcab939ac0c709b6bfd49ff4af14b9be969e8931b1bce5f30704008904070407060001df888de19501048c9eba9ca1b3929c07b18db8a4c3b69e0e8dc9b7f9aec71dccdfabfaaf070400890008f0d48ddf80aec0108197d0d4dea61ecaee8cdd814096e4f6f707040089000000059de9ffe5ed9eeae00996bf8fb68cd98410c5b2d98ce68e1fcd96ac90da0704008904070600040728d89b86ef010e95e38cc08885d116fae2ff98b3e828a0f5bbf9cc48c9e2998607040089000005a6d8c89e9d0109dcd6f1ccb3aeaebe0effc0ccbea78eab18a68ad8a491f32acda6848092070400890407060000000000000000000000000000000000000000000003fe809c82f6cc96e20797b8a48cbeaf8c0ddcc5a8a791e61ce5ede3a1e23ebcb7f5d0070400890407050045e2bdd3db57c5ab908902068adbd4c5d2d3c8f30ad5b5e1b29d99b9139dcd8bc38ed724dee1cdb5ce4d8c8be1a6070400890006c1b0eed3a5b7acfa0bb5a2eaacaccbf414cab3fd82b78627a8f2cac5bf07040089040706000407158ed3f6930111d0ce8bfab29ca11cc8a3e680d1a2328b81b2eddc5aa5f0bede070400890000000000000000000028fae7f8cb0108b4dd99e5e7a1b3dc0dd0c99eba8285b517f2fcf4c2d4912b8ae2ff91a752a7d7eefb0704008904070500000000000000000000000000048400
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk93 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨31,1,true⟩],41,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk92 (.nil))
      400 684 0x8ca9fd18bbd0101a988d3df909890ac02e2e1f2efbd9fd70681d4b1cf91ea0ec2e6afb0ca0704008904070ecbae98a9e90102c082f1e79bf493ea04c0f8cbafa28b8408ce9befc1bbaa1288ecec8bb4070400890594d1e6b301dc9ba2910202fe98a3a5f5b8a6da059e9282a2f6a08409b89287da80b212848bc9f8a725eb9ab2960704008900000000000000000000000004070002dcb0d7a7abda91b504f488b8b8c0af8709aff1c7c3e9dc13d5e5f2b6910704008904070ee0beb1c3d50104abf5c0b7c7bbb6b20784dd95e28faae00cabadf1c88ce6169fa5d3f8f407040089040706929ba4a1c70106dd8ab6b1bfd6fabc09d6b4b1ba9f96f20ef5eb80d9e98a1896b5bd8aff070400890000000000000000000000000000000000000000040704070988a0f3ada10105b3d498efa6c9bfbc08e0d4c8d9cd8abb0facff9f84c7fc1bd6c3928be20704008900000000000004070000000000000000000000000000000004070400000293b2f7a5a0c685a0048e918899a994ff08d0829de5b2cd12db9483f1c92d98c3d8fe0704008904070004b7eba4facbc9d18307e3d4d5ebffa0c90e82ffb3fffec71ae59fabf89e389be5b8b6070400890407000000000000000000000000000000000000040728b0cb85f30105a3baec95f2fd8acb09a0af8988cbadd110d799aeffa0ff1fef97d09d8642efccedbe070400890000000000000000040704070500369180a2870106cfcffc83b9f9c2e60bce9fc0f6a2fda714f7b6ffeebbad27fef4c4c1de53f5a8fef007040089000eade69eb983b2bc1996b8c3b4d3802db1bcb8d0b256dad8dce601b5f987db0704008900000084000000000000000000000006b7dbf7c0b9ffffc80ba4a9fbcfd9b6a014abedf4c0adde26eec4cdb0ac51c6afb7a001b0f5faaa070400890407040000000000000000000000000005a900
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk94 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 665 0x4070407040706000b8b9ba2a5bb0103c6c8fd96dbe1a1e706b3c0eea5acd1c50c9dcffcdea3c619d59fb680c3070400890007d9cdbacac4bbf60df0eee680fbb01ac2cdf8afd137d38ec8880704008900000004c4e8aabec38eb8e307fab597d3aaa3e40eac8291b389ba1bb3cecba2bc070400890407060004070d8389aff7010cd38afe879599c014bfaa8d86dfee23f7e7d0dff8070400892c9bb2e6f9010ee3a089d8c5888816e4d0a7cfbddc24f5d6afff8d0704008907e8dfd2af0111fcf2c29bc1fab819ed93b8b389f927efa2cddccb070400891be4f980db011685d1d9b7c7b8cd1d8bb388bee0ed29eb808c9af507040089000000000000000000000000000000001ce4a8c78db30108b7a5eacd98c7e0980d80baac8e96ba941588ebbfafa2da24f8daa5bc840704008904070600040704070600000000000000000000000000000000000000000000000003baa6a09d98b3d0d9069db190d1bc9c8f0bf3ae8cd6ef9518fcc7c6d5d93696f4978b07040089040705005091aebcd50189e08097870205a3ad99a8f7dad28c09a097928c94c3d910d6ee9d828bdb1feec59ae3ba42ee9ff4fd070400890005d2d4bfda919ac89c09f390d3d2d2e38f11ecb3d48bfddd228c9df4dbce0704008904070600040706bcb284fb010fdeddb4bae1c39e19c0afd3b09cab2cdbeaacbfba07040089248badfab50112b1b2a7e384ed8d1cadaa8f89a7e72df8b7a3e1d40704008900000000000000000c9dabf283c7010abeecbda6e3f2fada1096f2edfb84bc821a9bb0b0c5dd872dfbb3c1eab6070400890407060000000000000000000000000038b093eae50107a5e88bd5e28fe5cc0be981e2a6c1819d14dcfaaace859c25aee5c7b4a647b1a3ba8407040089040705000084000000000000000000000000059600
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk95 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],61,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 407 0xab0a39c8eef010495c4a3b5a98ab3d007a7c1aea8f28ed60d96c6fb95b884199689bdba8b070400890407060004070cdfdd8f8b049ff4afd9020bcf9a96cba6b6a112e9d2f5cea184218191b295b70704008923c49c9aa50bec89b3b7020dc999ffd585918614f787dabc9aae21f4e0dedea00704008979f482e6e357c5fef6a10210c1bed7ded7a4f617dfd08b90e6bc24cfcee4b8d8070400896894e2e59f51d0f4a0b502149fe9ddfeade2e11adc928fe8dc8126b6edbdcaa9070400893ff7b9ccd5449cbbedc70218ccd8f2a591da921f96b6adfef4942991dbc3a4e20704008900000000000000000000000000000000000000001682faafe09707abd3bacadd0207dfb8f9d9ffb9acd70bf8fcebbf9cb9c513ada9eefd8fa021f7e79c81f307040089040706001ba2d0f09eb70109fce1c8d09c94dac70eac9f82abbb99b4168fe5e7ecd58823ec9cedf7a6070400890407060004071dff9181e978b0a6cba302179798d5a784d5e01ecbbca1b298ca2bff9ec9f4db43eca8fea107040089000000000000000000000000000000000000039400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have blk96 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk95 (.nil))
      400 744 0x40717e3a9f3c50103f18099f78ff4bc0892f1dea3f7ae11d6c4ed8ad20704008919a4dbfbcb0104f1f0d8d0c9f79109abdb8ec9d9cc13cd84b7e1f70704008903a4d7f0fd0105f0abc3c2d1cadd0accaab59c98b7149f99d0d4ae070400890eeda7ce83010781d8c7ba8f9cb80ca684be959ff21695d99babd4070400890ff0fea2ef0108a0d7b8a885fcb60db08c86feba9c17ba83cd90c20704008911dbcd83810109d2a8d2a2a898e60eefc3a6fbedde188c98e682f9070400890ac09ec4e7010bddd9a2c2ebb89610efdfa7cac7851a82d8b0da9f070400890ab2c2fbf3010eb1cae9e4f68fa512fe90f6bdf5c51ba782e2bf8d070400891bc6e6a5f10111bda4a7cbd7e6811693afa49e829c1d9dc2ad96b2070400891baa8dfce9011498adc9f6b8ed9d198bd0a09bf28b1fe69790e08f070400890407158bf6a6f4cf011880ebc19593bb821c98bcbeb7afba21dcd6dbb7b407040089040700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029992aa9dec96ad9504998e80b9829f9708e786a6daa283138d8febeae907040089040706000d9ad6c4edff2ac99e9ff6d50203a1c8a0ceab8f92e405f0e5b5b1a4a2ba0b9e95e7f395bc17c9e6b6acae0704008903dee6f1a90107a8a382f5b8b9e40d97f783babe861998d9ebede1070400890fe1be81d70108dd92e3aca1e4fd0fa6eac8bfcafc1bcbb5a6e0c6070400891784c5c293010aa2ffbdd6e69f9010d2d09694dea71d97f2a3ad880704008922f0be909d010c8086a0daace0f912c0ecaca2bbdb1dfe90e1d3aa070400891abbd7beab010ecce2f5d3c5dfe914ffd696c1c0a620b0ec9cc68e070400890b9d88f8870111f3ddafc0fdf4c917d091d2bdffe921fda99992d10704008917bf85dfcd0115e090d4b4c7abd81bc8b3c3d893b124b084d485b50704008904070000000000000000000000000000000000000000000000000000000000000000000000000000000005e500
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk97 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk94 (.cons blk96 (.nil)))
      400 464 0x5b1ffc4ccf714afa6aebcfd0267dfe89cbcb98d8701e18ab8f1eba2f0049fcbf8beb3a80bc8b6a7ba9c0704008903ce958093010192cbc9b8f0c2a0d802b3ccdfadf4bfb6059baaeb8ad3ba0ccbd6c69ebf07040089040704cee5a3bea7010295be99c7849b97ba03f4a0e7e1b4d58007bbdbabbdf5df0fd5b7a2cba807040089040727dfe1db99bf29f9f79ffd950203bae6cc898dc5849405cdb9d5fec6c5d509e9ffb6ab869411dbf7e093ee0704008904070407238397aec4f31cc7c9eae5d102078db6cba9dce6dffd09b088d8ebebf9810dbdf8af9dfcfe14e5d8bcc0d607040089000000000000000000000000000000000000000000000000000000000000040705000001a0eda6f995ab8d8202d1c3e4cdfecde505dca29fd8f6b40de8bfb1fdac0704008904070002b0bde183c9bfc6b404a4f6c6ae8dc1ea0898d8f791b2cc1198c58ceffe0704008904070ec4bdf8e5a70103e5f0c2be83a7fbf306939fd096dcee880ae4b0b8b5eff513b8c8f491df07040089040704070ef5ffc682bb0107e5f2ac99bb90d8f00aa4e7b18b95a4be0ee5eafd9ff0c416e8cecf84b007040089000000000000000000000000000000000000000000000000000000000000000000000000000003cd00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk98 : (⟨[⟨3,6,true⟩,⟨7,2,true⟩,⟨31,2,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 522 0x40702a0b2b9fd8a0117ffeab4cab2e4a68b3488a7f8cacfe6c67ddef8ced8b9b602d6b984b2f3c607fbafddbb98070400890407050000748a988ed794b2e601f3c9eba0f3df990490b88788bc9009fc9d8ed3980704008904070001dbddb184b2b1bab0038c90f59fade28e05f4e58bf790d80cb482a5cffa07040089040702fbf2e59ad30102ded1a480f9f19b8f04b88f84efdc95ac07e493adaeecf90e83f0b4f8bb070400890407040703b2f5db9ff70105d090f783e7b3ccd407b6a3c4d499cda20ad6d8c09d86c810bbd5cbf59c07040089000000000000000000000000000000000000000000000000000000000001acade1b4c9c3f4fa02c9a3ebe2c3f0bf05b2f9afe3de8e0bdb80e7d3fd1ca49ef7ee0704008904070002e3b2dab7f5be8ba804ef94c3b2daa39508e3b8eb8aa4bf10e2a3fe9f862397d680b9070400890407040700000000000000000000000000000000000000000000000000000000000004070001c6dfb9808be0ec9c02fbd8ddcec0bed3069cddeeb3b5b10dc0c0e4d5b520cec0d8ba070400890407000399e5b4f28ef8f8ff05cec58deb94f8e50a8fb2d69ef8cb13aae4d0d9ca28c8ff9cd207040089040700000000000000000000000000000002b8a1a1e8a58183de04b2f9a1f5da93e408b3bdd1ffb7cc11d0dfe2ceb9269fffc0925cb0a5ab07040089040700000000000000000000000000000000048700
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk99 : (⟨[⟨3,6,true⟩,⟨7,3,true⟩,⟨37,1,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 422 0x3f0000850013c4d6d6d68de5fdfe25a9b4f08bd5cab14ea8de9596b1b101a9f4ca8fc8ab039aacefb1c90704008915ddc6acc90699ddbb8d09aa8bb6af0337a6dccea6e5e2b969d3c484b398a601ddd99fc68ae603e0fc9986cc0704008903b0b5b8e1830149e5b0b2fdc88ff4018584a4e38fb88201fe93d3d0bbfb0495a7928dbd070400890283f9c394e106f39dfe928509aaf09bd0d7035b999ebab7d1d6dd019ff492aaec89ee02a0a4a8a1fcb804a6e08fe58d070400890994bc88869f079ddfced4fb06a2b1b1fca90375dff2fbdf9b8dd301bee4a59b90c5e002cec391f3f9ec04db8b88ebfe0704008900000000000000000000000000000000004ff2aae5aeceafe40190849ad5b1e3de029395b4edd1d104c1b39d89d109e4d58d8b070400890be2a28fcefd06f6dec9d8910b8d94d19adb0371bb8ee1d08fadad01c6f99890f0b6f102e6d589a09dc305ad9af199970704008900000000000000000000000000000000040702baf18efa95017bc1a0cfa0efe0bf01d8c8ab95bef3990386b6d8d281c305e9f28585d4070400890000000000000000000000000000000003a300
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk100 : (⟨[⟨3,6,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x13d1b5adab9902dacaccdda504ad8dd6f2ab07d293eb9cb709a4d6f5b1bd0510c5ffbadaf283c2dc1fcea8ffb98db6b142aad1e9edaae1018ff4afad9eff02dbc6f798d10704008911f3f4f4ff1299bbd1d5022eea93d18c87b3f959bbc29598f98401bbddb4e79d940397a3cdd7960704008902baf3a9c6b1013ebeb08087ca98b670d3cdc2e7e78001d79bf3cff09f03c3cdb7eeed0704008904070691c0a9aed908c5c0b5e4f30263db9d8182ad9ef701a1c7d4a28786e2029ba49cc2dcf603fedac5b98c07040089040704b38f8bbff305809dd5ead102019ab9bbe49dbcd49901de90befc828f9d02d6c7d9b2f5a404ab84afd0e307040089000000000000000000000000000000000000000000000043d5d7f5fff982ae79ffb7dfc69afc01e988bcd3999103e987a584c108a580d09f0704008904070888e1e28b950ae7ebd2d987027c87e3e7cb91daff01c981a1dbd7dbe402e0baa9caec8e04fbb4ef839c07040089040700000000000000000000007c93ccfd9ff98b8c01c994b5b7bf8d8002e0dbf4be9df104fbf1b5949309bee9ef800704008900000000000000000000000003a600
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk101 : (⟨[⟨3,6,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 452 0xeace08be3b4d299a71bb5828b84cdd2bc39c397a1d38df17ce6ae90cc8e02adb3cb978e070400890010e9cdd2e1ba91d9c72092ad96bc8bdcfd43b9b2dda887e10192aa8aa19ca3070400890407060006b691ebdf0cda88a3f5023697a8a491fa9fa061d78d90bd9bb601bacec38ea4d30387cac5bdb20704008904071ccc89a8b709c4838dbd0256bb8798a7f3c596018c8bb7b2dde8c101f5d1b5a68dd203baeb8efadc070400890407040709de85a1928b09ecadf0b0d90201b1c9b4a5feb1a6a901eaa9b99191d4e502d180d295e2d80487dbfd96dc070400890000000000000000000000000000000000000000000000000000003ad7d9eb89ecbbb569e69cc6b9b58701ca8fdaebebdc03a89096e091079891deee0704008904070a99cd8fa3bb06f48ebdcbe9026bc9f6decec1cdf301aea6e2b4ebe29202b1d0a0a4c5d504a6fed3b8e70704008904070407000000000000000000000000006bd682d8f8c7fdea01aebaaebf8ca0a802b1f2ce81f5ee04a7bccbdfac089dc7e8c30704008903a586e2cd9f010196b8f7c9e6d583f601e881b8b490b98602f7f5afd2ebcc05939297f6f207040089000000000000000000000000000000000000000003c100
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk102 : (⟨[⟨3,6,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 416 0x40702f59cd78faf02e4e4d0afe5021aa5bcab8b96b8e53795fcc19ddfa677d8f1f5d3ff02a189b2c2de070400890000708cbef8e9a7010fba9fd7bfded3cec31dc3abaafdcbe0d13dfab594f8ecc50186b4fc82868f070400890025a699a3d0c9a59c47a0edb6d8fcd60195c2ebf4ef8c02c4b1c7b3dc07040089000007f8aac8bf12f3d1d4d318b1a59add23accca6f128ea9fecfb0531e2d4ed98fccdff59dd91e1da8bed01abb5e0fdc2fe02e7d9dca4db07040089003dc1b3b0ecaa8df66bedb5a2e6a39901c2b8d1cefb8302f3bcb8cab00704008906abb6e2d3970f899badb9cb13b88dd2ece50583898f939909b1fbb4c6b3054fb68cd69b8497cc0180d7d3dcd995a601e1d1e6fbfafc0396e4cdbbae0704008901f78895ced701629c8e9bbcb3dbbc0197bca8b6da88e001f5b5fdb9ecce03aeaa8686d807040089040705f093a2cdeb0aad8dbfe78f1a9ab5cfb3e103b9d9eacd8513a781fa99d70501a38f9ea3af94e6ae01d79ffddcedded802b5c9a9a8889903ddb4f79dab070400890000000000000000000000000000000000000000000000000000039d00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk103 : (⟨[⟨3,6,true⟩,⟨7,3,true⟩,⟨31,1,true⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk100 (.cons blk101 (.cons blk102 (.nil))))
      400 404 0x4d4c6e5b283baa5a30a8e9be0a78e80c918b5d3f789f6a542c0b6a3cedb01c5fba7c3a104ea848af90704008906dbb4a6e4e705d69ca6cedb0be8dcf2fdd50ae3c4f2e7c903cbeca6a2c30505b7eaebebb489b1960be5cde1a3cc8bcf1cbdec8cdfcfee4dc98df1d8e501e6f4b59fe3070400890010f9d9d199bb918724e392dddc8fb558e899f5d4e101f1f09b81df05d080d0ad07040089000001969ce487e303d2d1e885a10208bb8dfdae9fd4e6f811e0e0bdce94a39a26c2dc94ece8d65d8493dbb4d101fdaedbe8c607040089000000000000000000000000000042000085001ab29bc3accdb7cf37b0dbaad9b39b7892f3dabbb102a295c0bfed06969faa9312b0adc907040089000041000085000000000407040712f2a8ffa901018786acc2f3c78eb501dae8a1a09fd7c902ffd6afe4b0b805b3d981b4ee07040089000000000000040700000000000000000000006da7be84f298dfcc01bfd581e9828bdd02d9c4c497bbc7059490a6c7bc0ae997dba617bd92e607040089000000000000000000000000000000000000039100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk104 : (⟨[⟨3,6,true⟩,⟨7,4,true⟩,⟨31,1,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 741 0x76dfae95bc80fee10281cef196db91a304ee95bab282d70d9eb4feabc927b3eb8feb0704008901eacfffb79373bf93f49737f6de92d901f1f3aed4dd01b6aaf8f39f0501b0a0e6bdbba0fe9a02f1ecd991e188a706a2b19ed6a0d00f91eaebf288299dc0f7bc070400894f8de3b2b364aae28e91020291c18efdee83bec2048ac38bb7919fb808c8b8ebf5e59612cadcf9a8da2cf0ecc6df0704008900039b8de9cdbcb58ab705e593c1ff8693f50b87f7b7b1e1d6179b91d8f99332adedfdd40704008950f0f8aec777b5aed6ed0204b3fd91b59bf097f407dcf29b83f1e0da0df6e5aba9a1e01acdf78c89ff37eaefb4c8070400890005f2a3c9ebe6a5a1cc09c68fc296adeba610def2f0c3a0fc1e97a09de5ae39d4c59c990704008902ae8cc3a7fb02bdfad6e7df5a9089b89169fe9cf7f502ddd6fde7a70507ff93e5e7dacae4900ca9f0a1d1a4afb413fcc7dbe1d6b52382de9890f43f91c6d38e070400890000000000000000000000000000000000000000000000000001b8f1f395a2efca990383fbcbf1f185ad06c9d888b893c70ff0e0e1d4eb2ba08289f50180dfa6ef0704008934ffb9f99d67a7c3cddf0202bbb1dbdbe899d38b04dac49e83bbcdc709f0aabae7e5f215b6fabec0c533e0bffca4070400890003da8682ecb98ffecc06d6cfaeccc2f6ee0ce0dabea3b1b71ae28182d6df3a88d8ff990704008972898288c95bc6beefc302058aa7cfc0d7a8a8f408f4a2b3de90aac51087d988c4de9f1ed7a6ab878440b0f2828e070400890006e5de9df09fe99aca0b8198d7a5d5cae213a6f4f5ffb5c322e6cdb0d5b142bea5838a070400890000000000000000000000000000040728fff4f8ad0105c3eece9dd4a389cc09d997eeefcfb19011bdd0f1acb1a221b2f0bfdab6468a9eb5eb070400890407000000000000000000000005fde188b8eda7b0b60abed9c594e4bdf712f4d28cf4e5dd2490c192f7ee4be7f1cfc001a4bcc094070400890000000000000000000000000000000005e200
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk105 : (⟨[⟨3,6,true⟩,⟨7,3,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk99 (.cons blk103 (.cons blk104 (.nil))))
      400 500 0x3700008531000085000000000001da9ee29988da95bf03c9f99bd8a386cb07e1c1c6f5dfc112dfb6bc97bd3386cdc4c30197fbecd90704008964f6e2cafb6cd19bd887249b899dad0302f4afd9ff8789a3ef05c7b381f2dddffb0bd4e2d3dbe28019a6c6ebee853d8db4e096070400890004afd79c89bac9d0fe07f180b2ceaca6f40f87d2f3e5f5831fccf39aeceb44c7b097b907040089019adeafaabf78e6a3c9fb67ea9dd9d90305ffe294e6bfe1be960ac29cabbe9f92a512fafee7d1c8a3249cd1e4c7d64c81abcedc07040089000000000000000000000000040704d4cccef70106c3d995f6f6b1f5ce0bb9aab0fcaea2ea14d1dcd189d59027b6f08286f452de95828f070400890000000000000000000000000000000000000002f4b582bfdbe69e8b05c7bd95fbd1e1e90bd4f7fbddd5bd19a6f58aa1f73d8ea4b5db01a6b79f8503efb69f070400890407000000000000000000000000000000000000000000004000008500003d00008540000085001f93c7dff9b898c541afabc591dac9018de8efe8b7db02d6c0f3bdaf07a4e4bff115d8d4e30704008900000000000000003b000085003594adea84d2e4f365c7afb7bcbae101d58daf89b19503ceaa82a9ff08dcc8bfc317e0ee9d46dbe707040089000004070000000000000000000000000000000000000000000003f100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk106 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk89 (.cons blk91 (.cons blk93 (.cons blk97 (.cons blk98 (.cons blk105 (.nil)))))))
      400 750 0x34000085000000000df0a3d8952fcb80cb870218c09ea9b99ac8a9b735948585a7c092800180b0b2e8cc89f802ddd087d685cc0890dfb7cabe19b1948b90070400890407000000000000000000000000000000019bb8e4b9e2fea18502c696d0d7d3f3ed05c3d1d1e0f0c10dad81c5b9c924aeaaa9fd6c9ee09102d1f5e1070400890000000004070003dab6b2d3939385e806d7a6c9a4a9dde20ce2818c80cfd51ae4decfdfd60704008908fba9aac7df0104caa9aeb5c197d6c0088489b3cac4dac60ebdb6e7e7dd941bd4f0adbebb0704008900000000000000000000040700000000000000000407000000000000000000000007c6c6a6f89993cb0eb6c5adddfea91ea2dafdabfd41d693bdb7019ecdd39b03aff9c50a85df0704008900000004ccd9e9db89909f8d08a5a993a7e597e30febccdab1a2d2219ed19c8afa488eb2afe801ae94a2ce070400890000000004070000000004070407050000000000000000000000000000000000000000000000000000000006c1cc8c898efdd1cd0dd597a3e994f8f11dd2eaf4e1fdd347ccf1a689c701c2ffd7fad904c4bacd9b07040089000000000016c3d4defbae8b992fa2fba1bfdaad66c7c1d3c2c701f7d897a7eb05a2c7a6f50fd7fdef070400890000000000000007ffa1cd8beeeb92a510e3969fd5e097a924b2a39fe9e1fb57f296ab86cf01efaee2fad105c8c3e5830704008904aeffd6e08501baaac7cad70208eab9f1a1c4d28fcd12c48caccee1efb4289a9f90c2df8f618cd4ebc2f80288b8a2fbf50704008904070182f4b6b3d102a5f0bd859b021bbda1eaf1f8f7c239d4becdb4abef7d8bf4a5e2a802ae8ea2c3800704008900000b97dbadcf19e58ed38309d0f4a2ed189ea7c8a1088a8d988b0526fce4bfcff5e9c24abae88ec8b8f5019c9f8addc1f602d2fbebf1ef0704008900000000000000000000008400000000004de880b5d1fef501a3a3d6f4e0b902e29dd6cbab06d7c0b6bf1299f0e13697b3070400890000000000000000000000000000000005eb00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk107 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],47,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 433 0x40714f989b8a122f08de88b0201cdc4ceeafcb8b403afa4fbbad8ff07a7d6d9f8e2070400890596ca80b0b99d07e0c29dc5bddf0277af8aa1c196c8b701e485f19bdc84ec03dec2f3eecfe10704008901ffd6dab0af010282e8b6c7f2ade603eeba90add2e3088dc5c1e68207040089000015d0b8dcf9238d9dc9d30202b78d9dbeebdae204b0eeb1c7e9e408afbfe4b58d07040089188888b68715fbf2e7ad0202f39889e2a5a8f1058aececa78b820995aecca2ac0704008922bf95bc8319b8f794810203b4f59e89d4b2d605c3f584fde9f309d9a391c0c2070400890000000000000000000000000000000000000000088efd85b7fd017496a5cd94a8c9a901ddf8f5d897c3f303d1dc94aaad8f07f2b089b2cd07040089000298aecdb9c5fd970497cfbdff918c08e3f6c391811386acc3be07040089000010c4dcf2c9bf21dacff781d32aa5c9b99ddd3bbbbcbdd5f14486b5fff1fb0501acc498b89bafc0db02b785e0abd3ccc904d29e8c8ecfb409def5dabbff0704008932b182e8b510e5d6a2e70203838ce6c1e0ebac05b9efb59acd960ab59fae9fd407040089000000000000000000000000000003ae00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk108 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk107 (.nil))
      400 411 0x3b0000850022fb99adb4a4adc94becf3e0ac80db01b797f5df82af03f2f2958af10bcd89b5e3249ca9eb070400890000007fa7da8baa8cb5029499b28bc7df059b85e39ea30e98d18bbd2a9fd3c7070400890015ace2f0d9b48a85b62ce6abe8a4c3a7f36198cdd9c8ddf401eadd9ed5f39c04ffa1aad6e80704008923d1f6d1ff24f0eab0d50242bce4d796f3c5b1018bbec0b0d1d0e802aecf98d894eb05daed92c8e407040089040701bbf7cfc0e3017de7d4a2aebcaeeb01e2e7f9a2f49db903b1a882b79d84078d9fc1fa8f07040089000000000000000000000000000000000000006be1a8f0bf859ac801cdefb5a1b5c8f703affee395eea007a999c5e5cd11d7b6b9b407040089007ebb829fdeb8edf501f1ccb9e4e0afb703fafad3beb7a308cbebdc96c9070400890407060072c0df9cdf0988caa3def50201bbe7bc89bffea9b202d2cae1be999bc80586ecb8aab3f70acda8e5b5a00704008910edfbc1c90103a5b3ce82a689a905f7db9ed7898b0babb290caca070400890000000000000000000000000000000000000000000000000000039800
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have blk109 : (⟨[⟨3,7,true⟩,⟨7,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk108 (.nil))
      400 499 0x78cdf98e58eff8ce30fb3c1c0d0c39ec42599b1c2dd85ac65a7979abed802adc7fdd1e207adbba19407040089040767a7c5ae8922b7ecba830213efc9f4aed2ba8ebe25fbafcb9a88c1894fd4dbbb979c9f01ace9d7e4989f03a1b1fad2bc070400890000000000000000000000000000040704070289b890de8f010fb6b0d5bef9839ad620aefb8dcfcfe58c469c8fb5b5b5dc01a9cb94aa889903cdedaf98d00704008914d2c7d18b0ff2fb99d9022ffcb9afb793c4a564d4effee791ec01dab1d0a08fb7048fb6d2dc800704008904070382b6d8debf015ae5b5ac9dafa1b701a3d7a4d6f9ba8d02b8daaba9f7a0059095d8e8db07040089000000000000000000000000000004070062eab1f588f9a2de01b296ab8ec69bbc02d4b2a8ab89f305caa29e8acc0704008900000000000000000000000000000000000000000407040700000000000000000000000000000000000000000001c5fa98cac9f78d039fb0d5948cb1078594fc80931180b2d2872ea79a990189ebdb0704008904070000000000000000000181abcfe793d987ee01f78cd3d896abfa0486c0a9a89dff08e4f1c1e2840704008900000000000191e9b093dfed8dc60296cb9cf9e4fca404c8c9f5b481f809f49e98dfb2070400890407060000000000000000000000000000000000000000000000000003f000
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk110 : (⟨[⟨3,7,true⟩,⟨7,2,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 476 0x7d08aa4a18fcc889a0ec8e08891b6d0a21ec8f5d28fcad542a985ddc6cc01a095ec83d3070400890407000fdcbba39ae9bbf1ab1bc8d9f48bfbc7cc31d9cdad9ecaea5ef9c1d0d8f301c79eb9fd9507040089000000000000000000000000040704070407060037b4f0d2bca5010ec2b0e8b69296859b1a96a990feb9fffd3280cecabdfff468f6e5f8cfd207040089001fbdac9dfabec5ba38e09687918dc06cb5e997978401e3c0d6b4df0704008900000012c6bcb6dac4b6a39f20c3baceb2849ff93ad1f9f2a48ee37083ddb48fb40704008911fe9184e10126f3dcda88c7bcd0449bc98ff2f9dc7afdb6a7bd8e01eaf995cd9e07040089000001c295d0e69f01329dc2e9dfadf8de51b1ba8688d7a7018eda9c91d3c10281a2d396db07040089000000000000000000000000000000003ba3d2d58f010e8fc2edfbb684f7b219bad0efdaf3b9bc30d1b988ffe7f666879dc392b201ddb4c8ddc0070400890407050002ced7f1cdaf2da0f9c28b01f495fec9990315c7e9aabbd0a4fb9b25e7928eec87c2bc44948b83a9c8fa01829af4cb90a302919d98a8850704008952859496fd0130b3a9f1fcf8debe54ef8588dceab40199808991c48e02a4a6ac99e10704008900000000000000000000000000000000000003d900
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk111 : (⟨[⟨3,7,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],47,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 431 0x1d5e2ee878147a0fa82ab020787bcb8cd998eb5ad0dbe84d59b8fbfde1ca5ecb4f3d4f03db1c8bedaa40194a0e1e4cf070400890407040706003cdef7f9d387010ca5dbf880f8a0c2a71695908eb7e3cead2aac979283b2de58edbf9fc3f007040089001ad493979bb2de803087bdcfdaedb25be88adefbe601c0d48e92db070400890000000fdae2b09df8a0ebf31bc5ddcbe7aca4b931d49fdbccabd75eefa3e0d4ce07040089040706006aa2c4c2a5012ac4e79fad8387fc44f5fbc4cfb78b78ecd3acf69101d9ef92d4bf0704008904070000000000000000000000000000000000000000000bfb80b7d38e83ddc015c88f9ab4bdacbe29998884cdaacc56b8e4e5fec001bbc4fb9c8a070400890407050001eaeff487c903d08fb5b2c30212a1d6c2c1b6bae9cf2082f892b78d8a8e39ddd1b1b9efe86ea5c1d8df9701e7b7d198c5070400890013c5e08981acfbbdae22a2d0e3fbadc3af3de4a5bbb6dce57684b0d2fbc607040089040706005f9a95efb10134f697dc979ca9c655dff2cae9d6a60196adb3eff4e7028f87f8c7ed070400890000000000000000040700000000000000000000000003ac00
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have blk112 : (⟨[⟨3,7,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 780 0x2eb6f4b8e70103ce84bebfc396dbe007c9c289b7d4a79b10b7addc87f7f627d7e795f1a66c8aaee1d607040089040753eff8cec3010b9be695bf85afe817c4e9a2cddd863388a5bbf2aa7ba9e1ddef0704008900000006cbfbb0b1ff98a1cf0cccacd4e793bbd51ab7a587fe9c9939ac82a782cb07040089040706003b89a687bbd54cfb97c4cec70209e5bec6c8d19ddc9911d3e7e0c9a0ef9b21dda0818bf9fa46e392f3cdbd0704008917b980e09701159deaf193f594aa26a3e192a7c1904990ddf1a78f0199ba98f89807040089000010939af2dfa5010cc1cefbcb8caad2dd15f8a8a2ac80cadc27c6f0a18982e64bc8aeac89c40704008904070600040702b48190c6af66d5daece50221f0feecd4c3ac8436f382ffb9c7e560a1adcab7a401adc59389de0704008900000407040701a6f0f69ba337d0a7b3e10245cba0ecabaf8f8d5be9f3f5f1fc91018488bf95b58e01cbd5caa48607040089000000000000000000000000000000000000000000000000000000000000040704070407060001c4dfb7b1e9010ad4c9fcd8eab5c6d8139c8ae2cd9be5f224dbeeaf80b5854d8680e2d0c60704008900178ed99aafd5afa829d5fec8e4add64fcea7a5e5f001a786f89cf2070400890000000dcfc6fb8dc4dadbcc17f198bdc78a81992b87c796d1a29b52a1c58ecafa0704008904070600040714b28bdeab0124f1a78fc18ba8873be1daf78d8db468e598b6c4c101bcf5c3bcb30704008900000407040700000000000000000000000000000000000000000000000aafe18dfad6b5eadb12d9daab98d3d7fd23dd86b090c48f4afbf499b9db01a2d29ee6f1070400890407050001fa9af79dc701fa81bbd5ed020febb0bbe7cbd2f7be1be2edc486a5fac83288e0c0feddce5fd3cbbd8edb01c8dbbbe0da070400890010f9aef9d4edeaf69a1ddbe98f98a6a4d035c9cbf7aa80ba66ad89b68f9d0704008904070600018f91dbd2df012df29ff886e39c904aade2de87dea20182b0d8faec9801eb86d4d4b2070400890407000000000000000000000000040700000000000000000000000000000000068900
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk113 : (⟨[⟨3,7,true⟩,⟨7,2,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk111 (.cons blk112 (.nil)))
      400 712 0x40739f9df9ed30102cdb7bbecc3c0ab8c05bbd4f5989891b70bedf4fc898b8a1cd1f3ececea4dffdef4d207040089000485b491f9e383809407dcbdb3beceafda109a97f6c4b7a42393f794d7d454f3e0ff970704008904070008aaf0f583e2ae90aa0eced9a38faffcd41aacc399baaee232ab8499dab769cfe79ee60704008904074ffef8c4fb010f8fbfd79e9ef1feca17a8eec5e1c3d7ea25e49e868c99ad429ffcc9e7de77b7ebb3f00704008900000000000000000000000000000000000000000000000004070004d4cffaf1ccb3aed408f3e8ffe4bdf39c12d7e0c2d992c928c4f1f8eac261f3d4b29b0704008904070009ce9786fdc3a093a310ed83cd8ef9b6c21eb0dd83e8bc943a859ae6e7fb79e594c8f907040089040700000000000000000000000000000007a9b3ef89f4a6fbf70d99fc93fc9db2a9199cccdbd2cb9434f6e283b9e472e9e683860295a8c8b40704008904070000000000000000000000000000000000000407040700000000000004070006baddccaac1b4a6a00cabb6d0efe48fe019f29ac0e4a1dd389692ba8dbe0187d4f098a7070400890407000da8d0b4dfc8939dff17acf7faa5e7dbbe2a8cc0e98ca3b850b6baf0f38701a8e1bed9f507040089040700000000000000000000000000000000000004077d8ddaa8d1010febdabeeb9cfdd6d71be3b79be2cbaed63289e5acd3fee05fd5c9a1ddbf01c8dfd0a58d0704008900000000000000000407040705007c9b87f3ad0113f0c59ca7fdd5b5df22edd4c6d7d1e9eb3eebc7a78bfbfd7886e5eb94ed01fbf58a939007040089002b8d81aef485a3874bc9d4e7a4f2ad01889febe98ac30284a5f498f204a298fe9a070400890000000000000000000000000013a8e7e5f3f9f3dfd221eff1cedeccfdda3d88e7efa6f8d474d5ce8a90fe01f4e88ce0da04938fb3b80704008904070400000000000000000000000000000000000000000005c500
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk114 : (⟨[⟨3,7,true⟩,⟨7,3,true⟩,⟨31,1,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 435 0x40707f380b797bb0101bbcab4f4a6afdbe202d296b0c1b8c7c0058688aee9f5c00acbd6e6babd07040089040714e993c1e4f310d8a2aba1d10202abaa90c1b8db93ee03e4fecbae8aeff906d2b290b4e08f0bfd8cecf4d107040089040713ff9cc3ead111a388b6ce9b0203cfd2a994c7edb3d4059ae881d5d4d2ba0884ab99dabbbf0d8295b1e09f0704008900000000000000000000000000000000000000000001cb91fccc87c482dd02ee9ce683db8cc705bbd3d683a2bc0bbc908cd2a618f18b87e60704008904070c9ff1a1d98710a2bdf0c8ad0202f4b5f3a4dfbdb5e004dbb5a7acfaa5ec08a285e6a89ffd0ef3bb90e5a7070400890407000000000000000000000002f4d9f5dfb188d3e404dbefd5baf9d0ad08a2ec90cba7c90ef4f3cecaaf1cbeee88d30704008900000000000000000000000000000407040743d896ffe3010395b4b186c1a499950590eee694a2bde408ffe1eb9ea3e8109cb5e5b18a070400890000000000000407000000000000000000000002c892c1e1c6a0e09104bfb09f92bfc98d088da6a68fa8cb0fbddaae8a8720beaadcb246bdbc85070400890000000000000000000003b000
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk115 : (⟨[⟨3,7,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 428 0xbb2c0c2f1a103e695c0fb8b0219b3b688b991fdb8ae35a6d489aaa1c48173d1d98dddedc80297a3bf86ccf005f8caefe6ac0704008909b4b982afe50391bdd68ff7024ef6e3dae1e3f3d201a5cfa387f2f9b802e7a7d2c9c5a006e3e294dacd07040089006ffbd2bcf29dc28701d5f3ede6fadadc03c0ece8c0fb9107cde3b2ffee0704008911d6c8c796f105f29897dcfb020195b48be3c1fbb3a0028dad9e9fc9ecea0482cafadedbad08b7e4d1a58e070400890001b8d395f6cef2c5a802c3e2beffa9f2ee04c7d99ceafaac08db8fdbb1c30704008909e18686dbdd1c90bca4d39925a897b3cef737d7cdd1c6b340efa8e0c2910501eeb5d3c48389a2aa0382a6a9af83addf05a5acb3bf95ce09c590f9d6e40704008906d89ed79a9d0102a6eca5a0e7ceedfa03c6d9f2c282befa05e0dde6f4d89d0a8be78defce07040089040743ccf2f699f91bf8c9c0cd8530fcc1f5e6cb09a898c099d71eac90f5b39d0503e9d5c7c1a599a0f7058694c3fcb6aebb07a1a7cc97cfc80b9993b6a1a40704008904070000000000000000000000000000000000000000000000000000000000000000000003a900
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk116 : (⟨[⟨3,7,true⟩,⟨7,3,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk115 (.nil))
      400 420 0x32f1a5d6a6ede3a56eb2c4dbe3beaf028aceca97ceb305d68cbcb5ad10f1b48197070400890407018eeea8e3f50101a2d392f3cf80b9a602a59d8e9fe1ade804b099869aa4f60997bf86dcf00704008904070787c9f58dbd0ae2f4c784bf020283c6a4a7c5bfe1f503a4c4c1a7e282e605e1b09ead96e30ab1adbfde8107040089040704070ed49298b0d904f1b0ddbaf302049587d9a2c3c8bc9e05bfb5da8ba0b5ac07f3d4b6e3cce20c9893959fda070400890000000000000000000000000000000000000000000000000001b095db9198c6cbc202bdcd809eff98b804dee1b7eee5c709f99a8ca7b015ca9a9efd0704008904070ca197f7cbe9048b87fd99a30202c2f896d28ce3a0d6048b9f8991fe81fc0795bbdef79aa20cf68391f3d807040089040704070000000000000000000000000002c39cf7e4aa82e584048bdad0d4e4bee50796a49699f6a40cf7bfb4d2de18dadeb2ec0704008903cdc3f6c4b50103c3cfea858dc3b0bc05b8bdb684e586d808e8bcd189b0d10fbad8e489b007040089000000000000000000000000000000000000000000000000000003a100
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk117 : (⟨[⟨3,7,true⟩,⟨7,3,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk114 (.cons blk116 (.nil)))
      400 429 0x37000085000dfeebf9cff5bf9bf91ead9c8c99edc5eb49a795fbd496ff01c7d295d8f8a104d2a49cedf30ebfa9a4fb070400890000000004070000000000000000000004070407069cebb1cb810101ddc2a582eba0ddd0038fadcbe187d5fa05faf9becacfc20cc0f8d0faf5070400891ebff99ba1cb0d898fb0a0d704addabae09d030291e29585b5e3adc203e083e5e2f6ebbe06e1b3f4e3839c0cf5a7f9eaf80704008919e6cbe8b7b519f8d2febca908d2f0ffbee30302e1bcdd95a8ccb2a404bcdbf4f6e5b68107ec9bf3cce4cb0e92b5f4bb810704008900000000000000000000000000000001efeb8b8e84fce28d03b0b0eac897b1fb06ba85b4d4b49e0dc5aaeaa6c41db0ba9acc070400891e88ba9290ff23c0c9a9e2db269cd0f5cbc90302d4cdb4b0c2f7fbd804d59ce2edd0c5fe08b4d7f6dd89f41088fa90d68307040089000000000000000000000000000004070aadc8bbce870102f2e2b0c0a5b793fb058a8ed8c6d3959c099484ed95809a11bf8f80a88307040089000000000000000000000000000000000000000004070407000000000000000000000000000000000000000003aa00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk118 : (⟨[⟨3,7,true⟩,⟨7,2,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk110 (.cons blk113 (.cons blk117 (.nil))))
      400 516 0x300000854b000085040749000085480000850011fae7d7ebffc49e8f1fbee59381dfcf9b38e2e3b68dfbcd6cbae687ecdd01e3cb8ee8c003eddfdacf07040089000000000000000000000000000000000000040766ddc885e92c83c3b9ad0ed6c1938f0308ddecb6d6e3c6e9f810d7cba9b588d9af23819e879590874bfa808fc5cd01b7b7c6aaa307040089000d9092a5e4d0fa87cb17d4feddae9afacd2d9add8c93c0e45eeed284c28201cde7add1a607040089049fc1debde501e8f7cd88994dd2c4adb3031280e7eaa8b79af1e91fc9a88487e2c7cd38f5dfcdd0db876cdf84fdb18301e49794f8a807040089000000000000000000000000040701ab86aafabd0113ccdeb7c1b7b9eecb22aef0fdb1edc0c53dfab0d1ea8db776aec9e8dfd001f8afaff0d807040089000000000000000000000000000000000000040704070000000000000000000000000000000000000000000000000003d2d3c3c9e6c19aa807d39aa4f0f2b0cc10ccb0ada6e8ee288ac9a7afe26d94cfe8b402c4f8f6b607f6bafe07040089040704070407040705000000000000000000000000000000000000000407000de7a690bbc7eec6fa18f28ed3e2aed09c2fc6f3f0a38ad363e4c2f1f1b101d8bdf0c9b5048ae9fcba07040089000000000407000000000407040705000000000000000000000000000000000000000000000000000000048100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk119 : (⟨[⟨3,8,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩,⟨43,1,false⟩],45,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 496 0x99a85f7f0d50101c7bbeb8783ddfdfe03a2c7808edffbdb078c86c1aaecac119183d2f5f407040089040709e39aac98a10102f9c1b1eb9594eaac05a8cacf83f3d6960a949bf6c0e2d415a8a9e7f0e20704008900000000000000000000000004071cdedce88b5da2caa2d90204e8deb9bec784e40a8e91ddad9db215f7cfd7c5ee070400892cfbdfbae562d6f5e8f7020688ce9cf69ac0af0bcbd6b3b7e69418a9a4c1fba9070400892199f8c9d30b88d2edf10207a5c0f1a4bac7a30d92f8cab6f4a9198f96908d920704008947b9c9e7ad6bc0eecd8f0208d9e6aaf7918d880fa0fba9fafcce1bc0eafac2cc0704008966e4d6948122a1c7b1ab020a9f8396a59af3ca10cc98cb80abc41d8cce96e69e0704008900000000000000000000000000000000000000000ec294c3dfff0102dcccbdb2e2b0ac8b0599fd8c9c9bbbe90af5bafa95b7bd17d7e3d9a7f7070400890006c9a2febc81a9fa0cc79adcccb7fc1aacc0bc80ee3994cf8f9207040089000001bca8d8e8fb9550a4c284d5f10186e5d7bb979f1ae1c0d6f1fb51a2d68db3a9050485daedf4d4abdffc07a5ab81d2a8a3c60df78bbeaeb9e41d9dc8aef6b20704008938e2c082e712f695abcd020989c5f2c797e6dc10ae8782e78c9a1fa0cac6a89f0704008900000000000000000000000000000000000003ed00
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have blk120 : (⟨[⟨3,8,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk119 (.nil))
      400 467 0x23fc9cefd5bd18f3c59c89f913af99b2a49708a6c1ded8d302e295f4f2f1050180d5d78cf5be97d9029792eac389ddd005a295aaa99ed80eac83cfedc40704008917cced9a8f9d14d5c8ba8fdf0201b5e4f2dbbcf0a5a802fdbac4d2eae18a06bbc8e0eea4a60fced3f8b5e107040089000281edcfeed6f0ceab03eccfc2cddbbcaa0889d99cc6dfad11c2ccb5a28c070400890ec8eeefeec914edf28387c30202d88789c7cbdc92a604eca2b1d7cd828009a0feeab0f4c113b6c4f28eb8070400890003a999fa94ffd397fa05e9c7e7ded787a40ac08e8aacbf921487ed86b2c707040089000000000000000000000000000000000002fe81ecb393fdaf06bce3bbb8dfad0fd1c9c9c2f92acb8cbac77ee2c2e50704008900000002c3ad89a4b283ecfb04e9dfd4cd95899a0a90a0eeb0cddd15fc9bf3e79c3587e2e4f4070400890002fbbbc382e78989ef05d4f9adf2a0ceb50bf199f7b0e5f919e49e9d83eb070400890407060038d4b3b09ef547c0cfcacaa70204b3c5ff86d9d585b907f7fcb0e2cedbfb0f94faffc7ee9a1fe8eb8196dd070400891bdbf3dff70109c5f08fb4f49c8a119ae8e3f39bb020f0afabdfef44fed6dff807040089000000000000000000000000000000000000000003d000
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk121 : (⟨[⟨3,8,true⟩,⟨7,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk120 (.nil))
      400 553 0x320000850407040704b89e8191d901018ff9a5ddfffcf2da02ae86f4f9da96e7058fa6eec4e4900caecfaf97c80704008904070185c4e2a895010290b7e1c2cac6a49003eb93b3b5aaba9207aaa8f1c1cba80fb0f7af9ec60704008900000000000000000000000004070002a8c7aed1a3a9b9bd0496d1e4a6add3d707fdb395cb988e10dfa1f6dee10704008900000000000000000000000000000000000000000407040700000000000000000000000000000000000000000068f4d08bf8cc8eeb01e3cda58adcb4a104a5d7d2a8b19d0bd981e096e322e89d83b96cd88fd1070400890000000002b2f5cca2d101b98ef7a3fd02ae8bdcd6d301b4a587d7ff02a9a1ed8ad50501c8b1c3db9892fdd803a4bdfb99c9e0b607909ea5a8a6ba119b91ce85bf2ef084b18a0704008963a2b3b156c09786bb0202b6f5f697e0d7e2d004d1ffeda081a7cf09deb6a08082d815908dc7cbf53382d5f0bc070400890000000000000004d1ffe7cc91b9b709deb6949189a315908dadecc93382d5b2a5018af9d2db039dcfa107040089000001e2aec8c90102d59184c9ede3acb5058bdbe2c4c0c3b60ad7c4e1d2f2a81796ee90cbcc37fd9fdad707040089000000000003848dcfe1b186da8905e5bac0bfe3b8d20c93ec89b897f41aafb287baf007040089000000000003b5c8a0aec88ca8ec06c3f8ebd785f5860dda8eadbf86821dddc4839eb0070400890407060000000000000000000000000000000000000000000000000004a600
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk122 : (⟨[⟨3,8,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 526 0x49d4bde0cd010aeab3d691fe9ec9a816dd96b2d3f3f4c631a7b78ca2c0ea778ad9cbc2af02c4a884aa9a070400890794f7bdc108ccd9daeb0221d4a6cccbdcb8db46d0afb5d9d2da01999d80f4c0a102f287a1cc82070400890013e4b6c2eeb89dfefd25e688d1f1c7918f4fa881abea8adb01ac88d9d8c9f107040089040706000299dfa49add013fdb9db59abc8ea172eeb1b6bac4d301dbb89280efe203ccbb86a7c507040089040706ffc8f994e508f7a2d38ef70265d5ddcbe3ded7d401a4ddc581a1cd9a02a0ebf3df92c40488ddc9b9f207040089040704070bc2dac4b3e107dcbdadb6cb0201d0e7b9b1b8aebb920293c59af3b1a6e8038ca4a0f7f6a704e391ae95b507040089000000000000000000000000000000000000000000000000000000000000040704ccbb8a9f0133fda68a9de09ce763a6e3bfbec8fc01d0afe5e1c6b103c4889dedce070400890045adfcb9df8889c07d85adf18ec4ca01eef1b3ae88cd03f5a2b59bae07040089040702f5a4c2ffb9016ed6f6c0beaceaca01b3aa80e8be91bf02bab88fbadbae04b6efff83840704008904070407000000000000000000000000000000000000000000000407040701cdccd7fcf5010189dac19ece97a3ad01df8fb49e93deae03879ce2cdb5eb05c1a79fdeb90704008904070000000000000000000004070407000000000000000000000000000000000000000000000000048b00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk123 : (⟨[⟨3,8,true⟩,⟨7,2,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk122 (.nil))
      400 725 0x3e000085040702a2a788b8d560e2adbdc70206fad896e19cc0a9aa0f8cabe3a398fa9124bae4f2969ab263a5c6c1eadb02a7c98abafd07040089040705000000000000003f000085040704003e00008502c8d8abcaeb03debea3c6b902159780c2d3cfea90d928bb9dd3b2eebda454f3f2d6eef6b401b899e7b88ef603bceed0e0e407040089040704070600004ffed0b3d0c9ecbf01909aafcced9ad50293bfe0d5d89604c28c89e68807040089040720b8c18bb7017fd1f3d7f3f48efe01cee7c594f4c0f302eacfecffebdf058ddfa486e907040089040700000000000000000000000000000000000000000407040703c7b08ceabb01019ee6f4cceddad1b60281a6def9a4e5b103c394cba78a8706adae90e399070400890000000000000407000000000000000000000000000000000407000181aad2e0a58af4e701e2e3a9d2f5d0b30398eaf9fab8f5068d87c6cd950ce6f8e1d807040089000000000000000004070000000000000000000000000000000000000000000af8a3e0f9f18a869116faa5a1bccde6e931e6ccbff8d1f578a3a0cd92ad02c7c7c0a3d907cf87b9a517e48ad5070400893d000085040704003c0000850407005ebacfecbdc6caa301aaa59794d9aab502c5aab088fcdc05aad4dcbcda0704008902c887b1b5cb0174deafcdfeff8d9a01ccd8a9b2eaf98902f182b1b2979f05c0fee9e9aa0704008902e9c4bae5b5010196dcda85f7a8e7c401f49b8896c9b6d703ac9ab4f4ddcb0683fd91ef9907040089000000000000000000000000000004070580dd9ba09f0101919dfdc5d5bd88ca01fed490de8d8e8603cb8cedbfa49406ed8b97efa0070400890000000000000000000000000000000004070000000000000000000000000000000039000085004482fd89bcb4e79b0181fa9ce693f2990290d8cd9bcdad04cfcd9eebc70b94e3cceb1eb391f55abeef0704008900000407000000000000000000000000000000000000000005d200
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk124 : (⟨[⟨3,8,true⟩,⟨7,3,true⟩,⟨31,1,true⟩],43,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 428 0x40715969ef187e90104b2eec3d182e0a5e507f6ded9bdaae8ff0f92cde0b885a41fe3f2f29dae0704008904071ea3d99ba1d10a8bf3898b9b02078296eb82dbe4f2d40bafa3b0d296abbd13f7dbec8ae9d923f8a3e3a79f0704008904070c81b6cdb30480bcef91020ac7e9fdfac6c0bfe10f9899eed78ae5a517b6a4e6eac4fc25f9fe87ea8b42c68e9191070400890000000000000000000000000000000000000004e1c6eace9ea583e908caf4f0f099e1a710b3b5a293bebe22b5aac3bbd64ad5aaaebc0704008901c2abfbefc740e3fecfed0206c499d88cfdd4ce810bba9bc186fdd3b014d3a8ca81e2b627b9f5d296b152e4c6cbe7070400890008deacf085e4b7adeb0e9481b5c5a99ab318e99ce4f2c4d22cdffa9aed8455befad5cb0704008900000000000000000000000000000407040717938ed7d5a10109c0bebed1aabbb9b60fb382b4f0aaf0b61b80849dcbfdf730d6cc91a5dd070400890000000000000407000000000000000000000007d8d3ccf7c2b8e1df0dbec1f78ef8819e18a8cbcbf6efd82ebab8c4d1e761bde3dfd501d3beb7e1070400890000000000000000000003a900
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk125 : (⟨[⟨3,8,true⟩,⟨7,3,true⟩,⟨31,1,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk124 (.nil))
      400 438 0x198d889e5cf85d9ff02cba0dad5f9cb9d06a081dafdbba91182e1a0d09732d5ce93d5070400890297a5aedb9d018580a8bcd93bede5adb702b1eeea9ef301e8dca78fd10501e2d1e3c1adb6bb8603dbc8fceffaccb90887dfb3e5eff013bbe1caaff8358289e0a407040089018283e9acfd5af2bfceff0202dfd8b8a5f683c7de059ff1c7a0aa8ac80b81eea499efaa17f2d7b2ab8639db80f9c107040089000490cfdf83c4d4fbe907b981aba8d0c2cb0e9cd6cef7d38a1decb7ecfd8d40e0b3dfac07040089508193ada90191c68dd9e30205d598b0b79891f8ec09f7c8c6f2a6e98611f4b3bd8d95a0229bc1ef80a147e5e6c598070400890007c9f1d786beb39ad40ca3bbb795ed9a9a15c3b8eee1f7c426e7c7efacf24a92a291e70704008904adda9fedb503828d9ff39102aca6dff5ff0180d9dffbdb2af39ffec9050aa3cfe5f1a897a8b00fecf4f1f8e2fdac19d7ad989b96cb2d84908eb38c5197d4f7d2070400890000000000000000000000000000000000000000000000000001eddeeeafc294958703f2eef6a4e0edb308baa4dbdef6f914b5e9ca9f9537cec09beb01a5c5fad10704008900000000000003b300
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk126 : (⟨[⟨3,8,true⟩,⟨7,1,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk121 (.cons blk123 (.cons blk125 (.nil))))
      400 494 0x360000850000000298d082d096e68bad04cced9499c6f5d109fdc1b6d5e7f3188da7d692e741d2c5f5b901c3b49dbb070400890197ea8dcaf5798eabfde969e0bb97a30303dee8b286db93e6e80792e0a2bebfabbc0effbdb5bdf1f720c4a5e4ec924ec9959cc1070400890005cfd5ac888887f9890a91b6daa0c89cd313aed5b488dc8428d191d1fd9c5893e9c38e0704008901e6d4aa91c10185f0d7cfe501d08ae1ebf70307db9df7d8b8dfd7a10dc38592dfbb969218b0dfe88db9f42eca83bbb6a161debde9db07040089000000000000000000000000040730fd9688b90108b2caba8e98f9cc890edc99ac83eccfed1ac4eecbe2f0e732d9c3ffc8a36ab1b0a0c8070400890000000000000000000000000000000000000003deefccecdbe893cb0792ee85b8e2fea90effdaa8e6abfd20c4e4bebdb74ecaacd39b01d680f9c504fd85df07040089040700000000000000000000000000000000000000000000000004070000000002ebc1d79f8302fdd38cf7c70386dbe7e3e90398ed9dbcad03a1f5f8a8cf0501ecc5c787eae08bbc03f0ad9dc0d9daae08b4eae78883d214a8d487b2dd37aad1edfa0704008900000005bcf9f1c5d7a5dd0bbeecf0adbfc118f6ffde87c33c9ac7e7f701a3fc8aa903e88c8b070400890000000000000000000000000000000003eb00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk127 : (⟨[⟨3,9,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 488 0x1e78eb7d58902ae8ab4f7830204bc90b1cba6c1dcad09b0c3faf89eba8e14acc5aba187b731929bb0f6b60185eae5e79d0704008904076ab789aeed23bd838fcf020df3b7a3bb818ebc1d95f1f2a3d8a73fa4d29ad1da0198ebe8acfa0704008900000cb191eac2d5010895ef84e3ccc7d4b10fce89cfe8a7a3cb20e0d7abd6d6c74787fec987f5070400890013dc8091c3b3b0a425d5fcb8b4accd4f869ea6d0b401abbfb6f28f070400890000029acd909581872db09e86d1fb01fcacfc90cab50f908a829ba901de8ce88c93e3050c919eeea9ffa0bdde15f09ae5c6a6a8bc29e5d3d58df8f357d9c0aca5cc0704008921dbdbc3d902c58b99ebf3021aa7dcdfae968fda2fb7b282ba80945acf89cbafda01be9385b7a407040089000000000000000000000000000000000007ca90aac08affe4920ebdb0b2d0b3ca841eb1879080ec9641f5a2fdec8a019f98e7e7b5070400890008f2bd85ac80f9dddd10ff808a9ae1abaf23d3f7e387f1fb4dadb5dfcbd107040089040706006ca2c4f0caa701c1f9d4ccee8d020d9ae1c7fea6d999cc17e8919ecfef9d922dbfa6d5a09d845fbbb1d4bb960704008901a9a0e49ffd011cd1f294e4acafe533d0f7a3d5add762d282b8d6cc01cefdf8c4c10704008900000000000000000000000000000000000003e500
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk128 : (⟨[⟨3,9,true⟩,⟨7,1,true⟩,⟨31,1,true⟩],37,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk127 (.nil))
      400 512 0x2bae0f4a7c5c3b2d105aaeeb989edcef30cf196e884bde7238bb0c1bab968b9d7ecbb02c68bc183070400890193bafdc19502bae6b7d3f106dbaca6b19f68f7bd9bfb0589bdabf9a90502efca95e7c2cad4f7069dbaf989e79dca0f85f8cff185aa28fd8fa8c49279fdb0c8fc070400890008fa90a3aad1d09d13b6c1d7c0a6972ef594fcb0fb7fe2bec7e502fcab90bf0704008900000000000000000680ebbb8e9b068ac996afff01f9e5ac98f10283c387bad5069e84ccf3c70504d99a9ec6a3eaaccf09edc5dfca83ebd815b0f4cd97f6f533d1f2fbcfbc018cd1b6aff70704008969b0b5c6bb239091ece90207a4eac7c6e692e3b70df690acffcecdec1d9bc5fdf2cce13fb0f58efade019989ba9f9e07040089000000000000000df690d4d0e880b51d9bc6d187fff93fb0f6c3b1eb019989bdd2ff03a0f0fca109d8f9f307040089000028c887cdc30107ffbce1dceafdb7de0fa3a5e0f49ccf872086f4ffe7a4ef45c59eafa7c901a7f9a9f9b3070400890000000009dc94d7baeb0a8bc2b1908f0aa3999dfae10ad2c6f7d0850aea9de4bad70508debcd8e1948f9eb610d8e4d5c1a0da922383dfe9feb7f74bffba9a80ec01b7c4dca1dd07040089000aa0e4f0ff80e9fade13cc81d7eee8dfac298edbd5e092a05999b5c2dbaa0704008904070600000000000000000000000000000000000000000003fd00
      (by decide) ⟨18, rfl⟩ (by decide +kernel)
  have blk129 : (⟨[⟨3,9,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 403 0x5d1aec98feb0164fde7f1f1e1d3b201d3f381eefdb3d503cbdb939eaa8408d69fe196bc07040089040708c9d7af8e9f0101bf93b581ae90fc8402d8cea2a2f3cf9a0592aeaeafc9dc0ae5bdceb5ce07040089040706f396cfdef7168cdc9994fd0202b183f9e991b0dac303ee9d8b86d9ddb806e2cbc69da4a50c9aa6eccaaf07040089040704071a8b82c3e6cb1ffec8eaa2990204f2bc8380dfacbfa006bad78febefa6ee09a4f7c69fb9f40ea9c4d9e9c0070400890000000000000000000000000000000000000000000000000000000004070001d08be697eda0988702f793bbea8d89a505ccdad7c6f0e60bdff4ec96e307040089040707fd9ff3f5930102cc87e4d3b691b294049a82f2bcd19dde07afb0f4c79ff40da4dfb1d6f6070400890407040700000000000000000000000000000000000000000407040704abe7cb90a701039d93a592a4b3b986059db4a8deb7ded10995e0ffc592e210c48980fccc0704008904070000000000000000000004070407000000000000000000000000000000000000000000000000039000
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk130 : (⟨[⟨3,9,true⟩,⟨7,2,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk129 (.nil))
      400 514 0x3500008504070cd98f8dd0c7049ddaaf9aed0214f0a18697dbbc8e852da5b8c1bea5f3946db1af8fd59f8c02a9f3b1adb1d006f6e3b0d7b60704008904070500000000000000040704070001effe8888f08f97fc03b0d385c4a4a2be06bac6e2b9eda70dc6b3fce08f07040089040701928eddcebd0102fef99981c8c7a48204ecbca285e3deaa08bff9b9f8cccb0fa9afd89de90704008904070000000000000000000000000000000000000407040706a898e5e8e90103dcb98b9ef195c9870683fba484d692d20ac9ca91ccc9e61388a0d9b59c0704008900000000000004070000000000000000000000000000040700038483c6f4b89bea8605a8b0a895e7eac709cacca4aec48d12a7acbde9fe26b5988c90070400890000000000000000040700000000000000000000000000000000000000000407040700029bb2bad886ded8de03fef49abdb2819407d08884deade3108090eed4cb07040089040705e8a4d597e70103c49a9fdabf99b3f805dcd7f2c88bd4e80a84daff9dfbe7128c8ccdf8d1070400890000000000000000000000000000040704070000000000000000000000000000040700000000000000000000000000000001cc8af8a795f383af0385f2c1c58d96f506b291ee9fd8b90deef998b3ab21bed4febf5b9aa8e1028fbfb3070400890407000000000000000000000000000000000000000003ff00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk131 : (⟨[⟨3,10,true⟩,⟨7,1,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],41,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 463 0x2effeacc98701fee1a8d9fb01c692e6e2b554f5e2f3a91ca7a0fbe30508cee1f9eae3c4aead12d8b8a6d8bbde822d91fbf396eeb27af7df85f7b202edf9a3edf007040089001aeebbc8918ac8e73aa3dcabd6fad5018cdff794fb8102ffa8d4efbf08f584f9cd07040089000004b1e2f4d18301bba0fc9b81020db4b6c39683f5e4cf1c91d79192f9c4de3d85e8b6c7bded0193b78d8db69e0391c1d1feaf0704008934b2e7f0ab24a396d7cf1c9bae8ba10c8bdcf2c50483f4a6970529dab69081d5f4d857c1f7ef9ee4bd01bdeec0e6beb203cac4ec99a20704008924f98dad93c70118c1d6daf68b8dcda32eeaaf9acccadaf162a2acc09ab3e501d598cf98a7ef07040089003b9497cad9c9c3a07182a1cbec8abf01ed93b7e6bf880482bfee9b8507040089000004d383c78bf3059d8fbd8ed1024ef7b59c8aabb8b2018ea6cdf5aa89e0028fee87bde1c204babaf09ce80704008900000000000000000000000000000016deba8e9395f3c9da2bb8a2ccda8f8cc05b93b9f4f1c7be01c5e0b89bfad203ddcbf6eef707040089040702ce8584dfff0155f5f8a4f2d4eaf7019af3a2e2fbe4cd02a7f6fbdfbae004ecfbddf29b0704008900000000000000000000000000000000000003cc00
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have blk132 : (⟨[⟨3,10,true⟩,⟨7,1,true⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk131 (.nil))
      400 434 0x40746f8dac9df028b90b6df950209d6daa7a0ebe1d6cb14a7a08f9d85e68a2c8786e28fa4b16ab2ec8ee3d202a1e1cfa5bb0704008901a0fda6ea9b010f82819de88987d5f31cd7f38998fca5c23c98fbfa8ed0a50182cbeec5d5f402bbb2b1ceec0704008900000000000000000000040779a4cc97b50111a7f6aea286a9c4ff2189b4a2f2dca98645b39becf2e9be0196c888adaaf402ebcfedc4aa0704008900000000000000000000000000000007b0a5e0faaca99e831080d1f587a19ee926d3d4a998e3c569a2bce5a5bb02b9ae88a7c107d2a5d59907040089000000003c0000850029e2c39bdeebd5af57d2f887ece3fb01be93b28481d103cb9df6b58d09e2d6f8f31d8af9e9070400890000040700000000000000000000000000000000000000000407000000001bb0ee85acab12fab8bee3cf0edf9ddbbfa106a8e894f6c5028dcdb1d2970510d18cebe0f2ebbbff22f3cfb3f9becec84bdcbbbabbd1c501b6f09bd5d3cc03f28684c5e70704008900000031a59aebd687838567b6ffd5ac978901e0b1f2a1a59b049df68aa4ef0bc3eff0b122a9a6a307040089000000000000000000000000000003af00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk133 : (⟨[⟨3,10,true⟩,⟨7,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],43,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 433 0xdeaccf48ff90102aefaabe1e3f1a3ba04fbdaf99ae8d6c70ae395ca9be7b01a82e99ff5e80704008904070fd1dfa2bfb50104bdbbfbe5e98fc5b00889edf4e89eeef20fb79183bbd7c820b0c5a6dfe607040089040752d883b6a8fd39a1c5cf96ff0207938ecec19aa6e3910bcadbdd97828e9414a7eabdd7d9c724cf82d5fbe5070400891fdae4ddb70ac8f6f4bd0208caf0bde3a3e0e0ea0d9ed482dec0b2ba15b9e2efafe6d425cec0d388ae43e7d5f3b80704008900000000000000000000000000000000000004070004f0a5a3b297e8c3dd08e5bde5d588d7b710e696c491a9ae239fec9189810704008904071ea9d8a3bcb10107e49aaf8c9dbf88f00cce8dc7b98ac2be168e9ba3ecedc827eeadc9d2ce070400890407040700000000000000000000000000000000000000000407040706ea99a5e70109b19acb82f7c2e2fc0f9aa1adb3dee8f21ad4cfc3abb0dc3088aab4f29a5be9daca9f070400890000040701e0f793eaff01f7e389b1d5020d92d3f494e2988f9414a2f892e0e689b020ecbac8c28d8239cc99c5a4f867eadcf5d207040089000000000000000000000000000000000000000003ae00
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have blk134 : (⟨[⟨3,11,true⟩,⟨7,1,true⟩,⟨31,1,false⟩],33,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 425 0x11bca4decedc87a88325f3cdc4cba9abf95bc58afa96c1f501f9a6ae96a1fb05e68cfdc591128ce6fba93ecef1f507040089001690f4a6f2e0dae0993081fca8ffbc8ecb73fb8cecd5d4df02bbe7e1d0e6c107ac8b99d8d316f6f491db0704008904fb95a4cae70119eca9a5f4c6b1bacd3889b0afc4b99fa70187b685dd88a9cb02f0e7ce9e919508c9ecfddccf070400890050cbbdb6c4b5b2c501aeebaca89af88f03a6a09dded99308fdfb97e6cd1adf92b4f7070400890000007d8fb2d5d5d4a7a90286c689e69088fd04b9cc8cca84b70adfcff7de9b0704008904070001ece6bed29eebb2b703aaf4a1cdfaa6c106afcb8194f6fb0dafb2b0cdb7070400890000000000000000000000000001b9ccb28ad0f2f2f102e2c9ac8cd5e38b05e882e9908c870cce9391d0b51ebaa9b1e107040089000000000000000000000000007da7daf188f6d49d0286f98cac9b908104babae4c5f1830ae1dba0dbb71da888eee957a0f9cb070400890001d5fcfd98cbb9a88a0398e59b8ebff39006d9e5959ca9d40ec4fc82d386238eb5979a070400890000000000000000000000000000000003a600
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have blk135 : (⟨[⟨3,12,false⟩,⟨7,1,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      400 697 0x310000850005d5a7d3e3acb7a7ad0ca5c6ebfecad9c71dd8a3ecd3c2eb50edd9bafbf501f0d8b3fcef0704008905e491abd7ff0ea8b383ce930b9199bbd99d04e2e6abefb101cbcce3fabb0508b4c4e8e58ae9ebc311d2fbb68eeeecdc26a4e6f188b1c15cbbf3d2a2d801fbe9f9ca9b070400890296dcbadb9f04ab90bc9eb5020d86b0a5ff898cd3cb18f795cabf978ec834a89cbffea3ed71bfb2fde6c202928d84e4f207040089000000000000000000000008e7e5f6f181fac6c512bec2ffe0c7a0c9288e93c2dca9db60efbb9ca7af0287e8dff5f10691a8f6e307040089018e9ebf9ef12fb4eab4fb020f85e5d9d2be8dc4f81cdf90cfc7cec3e53ca8928bd59ca50182ece3ffa38b02bc81f1bfad070400890000000000000000000000000000000ab2eededff4fb8cb715e8d1a59fa5d8a32faaccc88fe9c972a88b82dba502b7a98af9db079edcc4a107040089000000000000000000000000320000850001f1e2c381deb5efdf048cc29c9de6f0bd09f2e191bbf3c91af9f2e0cbf7509dbae6f507040089049ad5afc7fd02f4f6978ab902a286caebd77ca7b2ae9329b7e68fb10502e6ec9dcea6cfb8b005f0feb1c5f0c1f50ce1cce2e7efda1ee9a68bcfaa53f8d1f9ba07040089019f9fcff1dd01cf93fcbb9f0204ace5af87def9ab8808a7dcb3d9a68dfa11b8899eebd28025eabb8cd5f85baf809ec507040089000000000000000000000002f7f7a1f18797d0e70694ebc999a694930dafb0fc8bbf9920a5939fceb557f89ed0cb0285e2f8f10704008901b9b3819cd301f099d6def1020581f794a7888eafa509cab0889ce3c7a5148db0b2eac6a82bcef681e78769aba4a19e0704008900000000000000000000000000000003bbcfc3b6e9b4caed07a2f0a8e2a0ab910fe3c3f8feb0b3268dade0c9a767e38286f902b4f491fb07040089000000000000000000000000000005b600
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk136 : (⟨[⟨3,10,false⟩,⟨7,1,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk132 (.cons blk133 (.cons blk134 (.cons blk135 (.nil)))))
      400 454 0x3a000085000193efe4febaf2b4ff02b6a5a9f8c99c8b05a196b3f8c8810cd9e3ffedfd22cbd4b68366fc819907040089000000000000000000000000000034000085040700000000040732c0cfb5fd010486d886ffdbe9d0d907def6c6d7abcdc2109fa983c3eea4239f88deb880558ed3f2bb070400890407059cce9ca90108adbcc38ae5ebf9e60ed39edd8a94e2801ab4dbb9ead49a32bad6ead59b69f0d1be930704008904070000000000000000000000000000040700098c8ea3b0f1cec9e30ff997a3debeb9821cdff0a3cae5d436f69ba3c0bb739ff68bb9070400890000000000000000040700000000000000000000000000000000000004072df2adeda70104e4b1b5cd91b4dba10991f79fdbfb87801396f890998cce29cdfbf7dfca64bedbceff07040089040768b6d0da9b0109eecceda9c8f396a411a5effba7c9bbea1f979afcf9e9a83bc8fffa96bf7cfffff3d707040089000000000000000000000000040700000000000000000000000000000004e4a2ea80a2add7eb0991dbafe1f985891396bdd1abf9dd29ccfd858ad764bca993bb0291cfeda506aec0ff070400890407000000000000000000000000000000000000000000000000000003c300
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk137 : (⟨[⟨3,7,false⟩,⟨7,1,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk109 (.cons blk118 (.cons blk126 (.cons blk128 (.cons blk130 (.cons blk136 (.nil)))))))
      400 466 0x2f0000854100008540000085000b9cdcf2d2dff89cd115b8e586fbd9d6ab2cffc7bad7c0a761cfa885e99501ebe1adffc105828992ff0ef7a48d070400893e00008500000000000000000000000000000000040701e4a6b3f49d01eeb5cae0df02039cf292dcbeb0a0c106e2b2d5b9d6e9b20ed7d1dc8ca8e323bbc0c3edb260caf3e9e107040089438eefc9d1010580d3ded0c4cbc9b909c7f7ee8cbea1c21488a1a3f09def2bc3e8df98a86990bbe180070400890000000000000000000004071990f48a9f0105e2cfe6a0ffb7dcea0b838cfecabff08b1790fffd8392c33297eecbfe85799a9eb4ff0704008900000000000000000000000000000000000004070000000004f2919889a10798f8d4c98d03b2d29ac5c305d9b9d785af01f3939d81e50505c5d7b09e8ce2f7cd0bd195e38ef2f7b4199edefbf4f78f3cfac5fafaf801a681bec3f50704008900000010b7829089e39d8722bcf1c9cd95b34ae5dcaeeef901b4d1b8b79503ebf983eb0bb8b2d10704008900000000000000000000000000000000000000003600008504070000000000000001e9ccbcd9d3a8cf03ea95fda2f89b08a7b698bab11488a2a2ed36d2b79301a2d4c9070400890000000000000000000000000000000003cf00
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have blk138 : (⟨[⟨3,3,false⟩,⟨7,1,false⟩],31,8⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons blk35 (.cons blk73 (.cons blk77 (.cons blk81 (.cons blk83 (.cons blk106 (.cons blk137 (.nil))))))))
      400 404 0x320000850001f7d0d5b9a394a4e504999dd3b4d4f9ff0a91bbc4cef1a31bcdc2e995ad5296b289a70280c5f3cf06f7c1a3070400890407040704070000000000000000000004070407000000000000000000000000000000000000005be7abb2d9d98301c796b78caef903e183ba98f50a9e83fafb1ebbd0915f8ea902c8f50704008938000085040700000001bcbbb1cdfcc8e1038bbbc8cfd79506d9fadcbbff109886c9c32c8b849d01839de7070400890407040704070500040704070500058de8ad89b30102bcd59aeed3a8ade004ab9ff6ffb1d2f807e981d6c3b3c60ef8b186dea40704008900000407050000000000000000000000000000000407040704000000000000000000000000000002c1c1dedd96eccf04e69e898494d50a88f1bae99915ec9d99cb34e193df018fd7c103abd3070400890001bae5ba99e2f1a7c202d0e0af9e9eb8ac0583acd2ccefc60ac5fd9492c216f0e1fbf037a19f9c0196bf9a070400890407000000000407040000000000000000000000000000000000000000000000000000000000039100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  exact closes_of_closedBelow (slots := [(3, 3, false), (7, 1, false)]) blk138
