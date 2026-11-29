import A089026Certificates

namespace A089026TwoDigit

open OMA.S_oeis_a089026

/- A rational residue is witnessed by a denominator invertible modulo M. -/
private def Represents (M : ℕ) (x : ℚ) (z : ZMod M) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, b.Coprime M ∧ b ≠ 0 ∧ x * b = a ∧ (a : ZMod M) = z * b

private theorem rep_zero (M : ℕ) : Represents M 0 0 :=
  ⟨0, 1, by simp, by decide, by simp, by simp⟩

private theorem rep_add {M : ℕ} {x y : ℚ} {s t : ZMod M}
    (hx : Represents M x s) (hy : Represents M y t) : Represents M (x+y) (s+t) := by
  obtain ⟨a,b,hb,hb0,hx,h1⟩ := hx
  obtain ⟨c,d,hd,hd0,hy,h2⟩ := hy
  refine ⟨a*d+c*b,b*d,hb.mul_left hd,mul_ne_zero hb0 hd0,?_,?_⟩
  · push_cast
    linear_combination (d : ℚ)*hx + (b : ℚ)*hy
  · push_cast
    rw [h1,h2]
    ring

private theorem rep_unique {M : ℕ} {x : ℚ} {s t : ZMod M}
    (hs : Represents M x s) (ht : Represents M x t) : s = t := by
  obtain ⟨a,b,hb,_,hx,h1⟩ := hs
  obtain ⟨c,d,hd,_,hy,h2⟩ := ht
  have cross : a*(d : ℤ) = c*(b : ℤ) := by
    have h : (a : ℚ)*d = c*(b : ℚ) := by linear_combination (b : ℚ)*hy - (d : ℚ)*hx
    exact_mod_cast h
  have hh := congrArg (fun z : ℤ => (z : ZMod M)) cross
  push_cast at hh
  rw [h1,h2] at hh
  apply ((ZMod.isUnit_iff_coprime b M).mpr hb).mul_left_inj.mp
  apply ((ZMod.isUnit_iff_coprime d M).mpr hd).mul_left_inj.mp
  linear_combination hh

private def rationalTail (a : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => rationalTail a n + 1/(a+n+1 : ℕ)^ (2 : ℕ)

private theorem tail_eq (n : ℕ) : rationalTail 0 n =
    ∑ i ∈ Finset.Icc 1 n, (1 : ℚ)/(i : ℚ)^2 := by
  induction n with
  | zero => simp [rationalTail]
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), rationalTail, ih]; simp

private theorem tail_append (a n j : ℕ) :
    rationalTail a (n+j) = rationalTail a n + rationalTail (a+n) j := by
  induction j with
  | zero => simp [rationalTail]
  | succ j ih => rw [Nat.add_succ, rationalTail, ih, rationalTail]; simp [add_assoc]

private def residueTail (M a : ℕ) : ℕ → ZMod M
  | 0 => 0
  | n+1 => residueTail M a n + ((a+n+1 : ℕ) : ZMod M)⁻¹^2

private theorem rep_term (M i : ℕ) (hc : i.Coprime M) (hi : i ≠ 0) :
    Represents M (1/(i : ℚ)^2) ((i : ZMod M)⁻¹^2) := by
  refine ⟨1, i^2, hc.pow_left _, pow_ne_zero _ hi, ?_, ?_⟩
  · push_cast
    field_simp
  · push_cast
    rw [← mul_pow, mul_comm, ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime i M).mpr hc)]
    simp

private theorem rep_tail (M a n : ℕ)
    (units : ∀ i, 0 < i → i ≤ n → (a+i).Coprime M) :
    Represents M (rationalTail a n) (residueTail M a n) := by
  induction n with
  | zero => exact rep_zero M
  | succ n ih =>
    apply rep_add (ih fun i h hi => units i h (by omega))
    simpa [Nat.add_assoc] using rep_term M (a+(n+1)) (units _ (by omega) (by omega)) (by omega)

private theorem rep_scale {M : ℕ} {x : ℚ} {z : ZMod M} (w : ℕ) (h : Represents M x z) :
    Represents M (w*x) (w*z) := by
  obtain ⟨a,b,hb,h0,hx,hr⟩ := h
  refine ⟨w*a,b,hb,h0,?_,?_⟩
  · push_cast
    linear_combination (w : ℚ)*hx
  · push_cast
    rw [hr, mul_assoc]

private theorem rep_zero_of_num_dvd {M : ℕ} {x : ℚ} (hd : M ∣ x.num.natAbs)
    (hc : x.den.Coprime M) : Represents M x 0 := by
  refine ⟨x.num,x.den,hc,x.den_nz,Rat.mul_den_eq_num x,?_⟩
  rw [zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natCast_dvd.mpr hd

private theorem scaled_zero {p : ℕ} (hp : p.Prime) {x : ℚ} (hd : p^2 ∣ x.num.natAbs) :
    Represents (p^4) ((p : ℚ)^2*x) 0 := by
  have hden : x.den.Coprime p := Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun h =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd) h x.reduced)
  refine ⟨(p : ℤ)^2*x.num,x.den,hden.pow_right _,x.den_nz,?_,?_⟩
  · push_cast
    rw [mul_assoc, Rat.mul_den_eq_num]
  · rw [zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h : ((p : ℤ)^2) ∣ x.num := by exact_mod_cast (Int.natCast_dvd.mpr hd)
    obtain ⟨v,hv⟩ := h
    use v
    rw [hv]
    push_cast
    ring

private theorem coprime_shift {p : ℕ} (hp : p.Prime) (b i e : ℕ) (hi : 0 < i) (hlt : i < p) :
    (b*p+i).Coprime (p^e) := by
  apply Nat.Coprime.pow_right
  apply Nat.coprime_comm.mp
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hd : p ∣ i := (Nat.dvd_add_right (dvd_mul_left p b)).mp h
  exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd hi hd)

-- Multiplication by P² makes the inverse square affine in the block number b.
private theorem translated_term {p : ℕ} (hp : p.Prime) (b i : ℕ) (hi : 0 < i) (hlt : i < p) :
    let P : ZMod (p^4) := p
    let x : ZMod (p^4) := i
    P^2 * (((b*p+i : ℕ) : ZMod (p^4))⁻¹)^2 =
      P^2*x⁻¹^2 - 2*(b : ZMod (p^4))*P^3*x⁻¹^3 := by
  intro P x
  let u := x⁻¹
  let y : ZMod (p^4) := b*p+i
  have hy : IsUnit y := by
    simpa [y] using (ZMod.isUnit_iff_coprime _ _).mpr (coprime_shift hp b i 4 hi hlt)
  have hx : x*u=1 := ZMod.mul_inv_of_unit x (by
    simpa [x] using (ZMod.isUnit_iff_coprime _ _).mpr (coprime_shift hp 0 i 4 hi hlt))
  have nil : P^4=0 := by
    change (p : ZMod (p^4))^4=0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  push_cast
  change P^2*y⁻¹^2 = P^2*u^2-2*(b : ZMod (p^4))*P^3*u^3
  apply (hy.pow 2).mul_left_inj.mp
  calc
    _ = P^2 := by rw [mul_assoc, ← mul_pow, ZMod.inv_mul_of_unit _ hy]; simp
    _ = P^2*(x*u)^2 + 2*b*P^3*u*(x*u)*(1-x*u) +
        P^4*((b : ZMod (p^4))^2*u^2-4*b^2*x*u^3-2*b^3*P*u^3) := by rw [hx,nil]; ring
    _ = _ := by dsimp [y,P,x,u]; ring

private theorem block_affine {p : ℕ} (hp : p.Prime) (b n : ℕ) (hn : n < p) :
    let P : ZMod (p^4) := p
    P^2*residueTail (p^4) (b*p) n =
      (1-(b : ZMod (p^4)))*(P^2*residueTail (p^4) 0 n) +
      (b : ZMod (p^4))*(P^2*residueTail (p^4) p n) := by
  intro P
  induction n with
  | zero => simp [residueTail]
  | succ n ih =>
    specialize ih (by omega)
    have hb := translated_term hp b (n+1) (by omega) hn
    have h1 := translated_term hp 1 (n+1) (by omega) hn
    simp only [Nat.one_mul, Nat.cast_one, mul_one] at h1
    simp only [residueTail, Nat.zero_add, Nat.add_assoc]
    change P^2 * _ = _
    linear_combination ih + hb - (b : ZMod (p^4))*h1

private theorem tail_prepend (M a n : ℕ) :
    residueTail M a (n+1) = (((a+1 : ℕ) : ZMod M)⁻¹)^2 + residueTail M (a+1) n := by
  induction n with
  | zero => simp [residueTail]
  | succ n ih =>
    rw [residueTail, ih, residueTail]
    rw [show a + (n+1) + 1 = a+1+n+1 by omega, add_assoc]

abbrev State := ℕ × ℕ

private def step (M w k : ℕ) (s : State) : State :=
  ((s.1*k^2 + w*s.2) % M, s.2*k^2 % M)

private def Fits (M : ℕ) (s : State) (z : ZMod M) : Prop :=
  (s.1 : ZMod M) = z*s.2 ∧ IsUnit (s.2 : ZMod M)

private theorem fits_initial (M : ℕ) : Fits M (0,1) 0 := by simp [Fits]

private theorem fits_step {M : ℕ} {s : State} {z : ZMod M} (hs : Fits M s z) (w k : ℕ)
    (hk : k.Coprime M) : Fits M (step M w k s) (z+w*((k : ZMod M)⁻¹)^2) := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hk
  have hi := ZMod.inv_mul_of_unit (k : ZMod M) hu
  rcases hs with ⟨hnum,hden⟩
  simp only [Fits,step,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  refine ⟨?_,hden.mul (hu.pow 2)⟩
  rw [hnum]
  linear_combination (w : ZMod M) * s.2 * (1+(k : ZMod M)⁻¹*k) * (-hi)

def sweep (M w : ℕ) : ℕ → ℕ → State → State
  | 0, _, s => s
  | n+1, a, s => sweep M w n (a+1) (step M w (a+1) s)

private def AllUnits (M a n : ℕ) := ∀ i, 0 < i → i ≤ n → (a+i).Coprime M

private theorem units_next {M a n : ℕ} (h : AllUnits M a (n+1)) : AllUnits M (a+1) n := by
  intro i hi hil
  simpa [Nat.add_assoc,Nat.add_comm 1 i] using h (i+1) (by omega) (by omega)

private theorem fits_sweep (M w n a : ℕ) (s : State) (z : ZMod M)
    (hs : Fits M s z) (hc : AllUnits M a n) :
    Fits M (sweep M w n a s) (z+w*residueTail M a n) := by
  induction n generalizing a s z with
  | zero => simpa [sweep,residueTail] using hs
  | succ n ih =>
    rw [sweep,tail_prepend,mul_add,← add_assoc]
    exact ih _ _ _ (fits_step hs w _ (hc 1 (by decide) (by omega))) (units_next hc)

-- The exceptions are absolute indices, so the same scan tests every child of a root.
def passes (M w e f : ℕ) : ℕ → ℕ → State → Bool
  | 0, a, s => (a == 0 || a == e || a == f || s.1 % M != 0)
  | n+1, a, s => (a == 0 || a == e || a == f || s.1 % M != 0) &&
      passes M w e f n (a+1) (step M w (a+1) s)

private theorem passes_sound (M w e f n a : ℕ) (s : State) (z : ZMod M)
    (hs : Fits M s z) (hc : AllUnits M a n) (ok : passes M w e f n a s = true)
    (j : ℕ) (hj : j ≤ n) (hz : z+w*residueTail M a j=0) :
    a+j=0 ∨ a+j=e ∨ a+j=f := by
  induction n generalizing a s z j with
  | zero =>
    have : j=0 := by omega
    subst j
    simp only [residueTail,mul_zero,add_zero] at hz
    have h0 : s.1 % M=0 := Nat.dvd_iff_mod_eq_zero.mp
      ((ZMod.natCast_eq_zero_iff _ _).mp (by rw [hs.1,hz,zero_mul]))
    simpa [passes,h0,or_assoc] using ok
  | succ n ih =>
    simp only [passes,Bool.and_eq_true] at ok
    cases j with
    | zero =>
      simp only [residueTail,mul_zero,add_zero] at hz
      have h0 : s.1 % M=0 := Nat.dvd_iff_mod_eq_zero.mp
        ((ZMod.natCast_eq_zero_iff _ _).mp (by rw [hs.1,hz,zero_mul]))
      simpa [h0,or_assoc] using ok.1
    | succ j =>
      rw [tail_prepend,mul_add,←add_assoc] at hz
      have h := ih _ _ _ (fits_step hs w _ (hc 1 (by decide) (by omega))) (units_next hc)
        ok.2 j (by omega) hz
      simpa [show a+1+j = a+(j+1) by omega] using h

private def BlankBlocks (p : ℕ) :=
  ∀ b : ℕ, (p : ZMod (p^4))^2 * residueTail (p^4) (b*p) (p-1) = 0

private theorem scaled_blocks {p : ℕ} (hp : p.Prime) (blank : BlankBlocks p)
    (r : ℕ) (hr : r < p) :
    Represents (p^4) ((p : ℚ)^2 * rationalTail 0 (r*p)) (residueTail (p^4) 0 r) := by
  induction r with
  | zero => simpa [rationalTail,residueTail] using rep_zero (p^4)
  | succ r ih =>
    have hp0 := hp.pos
    have idx : r*p + (p-1) + 1 = (r+1)*p := by rw [Nat.add_assoc,Nat.sub_add_cancel hp0,Nat.succ_mul]
    have split : (p : ℚ)^2 * rationalTail 0 ((r+1)*p) =
        (p : ℚ)^2*rationalTail 0 (r*p) + (p : ℚ)^2*rationalTail (r*p) (p-1) +
          1/((r+1 : ℕ) : ℚ)^2 := by
      rw [← idx,rationalTail,tail_append]
      simp only [Nat.zero_add,idx]
      push_cast
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hrq : (r : ℚ)+1 ≠ 0 := by positivity
      field_simp
    rw [split,residueTail,Nat.zero_add]
    have hunit := rep_tail (p^4) (r*p) (p-1)
      (fun i hi h => coprime_shift hp r i 4 hi (by omega))
    have block := rep_scale (p^2) hunit
    push_cast at block
    rw [blank r] at block
    have finalTerm := rep_term (p^4) (r+1) (by
      simpa using coprime_shift hp 0 (r+1) 4 (by omega) hr) (by omega)
    simpa only [add_zero] using rep_add (rep_add (ih (by omega)) block) finalTerm

private theorem scaled_partial {p : ℕ} (hp : p.Prime) (blank : BlankBlocks p)
    (r j : ℕ) (hr : r < p) (hj : j < p) :
    Represents (p^4) ((p : ℚ)^2*rationalTail 0 (r*p+j))
      (residueTail (p^4) 0 r + (p : ZMod (p^4))^2*residueTail (p^4) (r*p) j) := by
  rw [tail_append,mul_add]
  have h := rep_scale (p^2) (rep_tail (p^4) (r*p) j
    (fun i hi hil => coprime_shift hp r i 4 hi (by omega)))
  push_cast at h
  simpa only [Nat.zero_add] using rep_add (scaled_blocks hp blank r hr) h

variable {P : ℕ}
private theorem units_block (primeP : P.Prime) (r n e : ℕ) (hn : n < P) : AllUnits (P^e) (r*P) n :=
  fun i hi hil => coprime_shift primeP r i e hi (by omega)

def initialState (P r : ℕ) := sweep (P^4) 1 r 0 (0,1)

private theorem initialState_fits (primeP : P.Prime) {r : ℕ} (hr : r < P) :
    Fits (P^4) (initialState P r) (residueTail (P^4) 0 r) := by
  simpa [initialState] using fits_sweep (P^4) 1 r 0 (0,1) 0 (fits_initial _)
    (by simpa using units_block primeP 0 r 4 hr)

private theorem blank_of_checks (primeP : P.Prime)
    (h0 : (sweep (P^4) (P^2) (P-1) 0 (0,1)).1 = 0)
    (h1 : (sweep (P^4) (P^2) (P-1) P (0,1)).1 = 0) : BlankBlocks P := by
  have oneBlock (b : ℕ) (h : (sweep (P^4) (P^2) (P-1) (b*P) (0,1)).1 = 0) :
      (P : ZMod (P^4))^2*residueTail (P^4) (b*P) (P-1) = 0 := by
    have fit := fits_sweep (P^4) (P^2) (P-1) (b*P) (0,1) 0 (fits_initial _)
      (units_block primeP _ _ _ (Nat.sub_lt primeP.pos (by decide)))
    apply fit.2.mul_left_inj.mp
    have hcast := fit.1.symm
    rw [h] at hcast
    simpa only [Nat.cast_pow, zero_add, Nat.cast_zero, zero_mul] using hcast
  have zeroBlock := oneBlock 0 (by simpa using h0)
  have nextBlock := oneBlock 1 (by simpa using h1)
  simp only [zero_mul] at zeroBlock
  simp only [one_mul] at nextBlock
  intro b
  simpa only [zeroBlock,nextBlock,mul_zero,add_zero] using block_affine primeP b (P-1) (Nat.sub_lt primeP.pos (by decide))

private theorem square_roots_of_check (primeP : P.Prime) (e f : ℕ)
    (ok : passes (P^2) 1 e f (P-1) 0 (0,1) = true)
    (r : ℕ) (hr : 0 < r) (hlt : r < P) (hd : P^2 ∣ wolstenholme r) :
    r=e ∨ r=f := by
  rw [wolstenholme,← tail_eq] at hd
  let x := rationalTail 0 r
  have hden : x.den.Coprime P := Nat.coprime_comm.mp (primeP.coprime_iff_not_dvd.mpr fun h =>
    Nat.not_coprime_of_dvd_of_dvd primeP.one_lt ((dvd_pow_self P (by decide : 2 ≠ 0)).trans hd) h x.reduced)
  have hx := rep_zero_of_num_dvd hd (hden.pow_right 2)
  have hu : AllUnits (P^2) 0 (P-1) := by simpa only [zero_mul] using units_block primeP 0 (P-1) 2 (Nat.sub_lt primeP.pos (by decide))
  have hz := rep_unique (rep_tail (P^2) 0 r (fun i hi hil => hu i hi (by omega))) hx
  have h := passes_sound (P^2) 1 e f (P-1) 0 (0,1) 0 (fits_initial _) hu ok r
    (by omega) (by simpa only [Nat.cast_one,one_mul,zero_add] using hz)
  omega

private theorem child_of_check (primeP : P.Prime) (blank : BlankBlocks P) (r : ℕ) (hr : 0 < r) (hlt : r < P)
    (ok : passes (P^4) (P^2) 0 0 (P-1) (r*P) (initialState P r) = true)
    (j : ℕ) (hj : j < P) : ¬ P^2 ∣ wolstenholme (r*P+j) := by
  intro hd
  rw [wolstenholme,← tail_eq] at hd
  have hz := rep_unique (scaled_partial primeP blank r j hlt hj) (scaled_zero primeP hd)
  have h := passes_sound (P^4) (P^2) 0 0 (P-1) (r*P) (initialState P r)
    (residueTail (P^4) 0 r) (initialState_fits primeP hlt) (units_block primeP _ _ _ (Nat.sub_lt primeP.pos (by decide))) ok j
    (by omega) (by simpa only [Nat.cast_pow] using hz)
  have hpos : 0 < r * P := Nat.mul_pos hr primeP.pos
  omega


/-- A scan starts at index a and includes the initial state and the endpoint. -/
theorem sweep_join {M w a m n : ℕ} {s t u : State}
    (left : sweep M w m a s = t) (right : sweep M w n (a+m) t = u) :
    sweep M w (m+n) a s = u := by
  induction m generalizing a s with
  | zero =>
    simp only [sweep] at left
    subst t
    simpa using right
  | succ m ih =>
    rw [Nat.succ_add, sweep]
    apply ih (a := a+1) (s := step M w (a+1) s) left
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using right

/-- Join two overlapping endpoint-inclusive scans using a certified boundary state. -/
theorem passes_join {M w e f a m n : ℕ} {s t : State}
    (first : passes M w e f m a s = true) (boundary : sweep M w m a s = t)
    (last : passes M w e f n (a+m) t = true) : passes M w e f (m+n) a s = true := by
  induction m generalizing a s with
  | zero =>
    simp only [sweep] at boundary
    subst t
    simpa using last
  | succ m ih =>
    simp only [passes, Bool.and_eq_true] at first
    rw [Nat.succ_add, passes, Bool.and_eq_true]
    refine ⟨first.1, ih first.2 boundary ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using last

/-- A finite interval with certified endpoint and an optional nonzero-numerator check. -/
abbrev Segment (test : Bool) (M w e f n a : ℕ) (s t : State) : Prop :=
  sweep M w n a s = t ∧ (test = false ∨ passes M w e f n a s = true)

theorem segment_join {test : Bool} {M w e f m n a : ℕ} {s t u : State}
    (left : Segment test M w e f m a s t)
    (right : Segment test M w e f n (a+m) t u) :
    Segment test M w e f (m+n) a s u := by
  refine ⟨sweep_join left.1 right.1, ?_⟩
  rcases left.2 with off | l
  · exact Or.inl off
  rcases right.2 with off | r
  · exact Or.inl off
  exact Or.inr (passes_join l left.1 r)

private theorem no_first_cube (primeP : P.Prime)
    (ok : passes (P^3) 1 0 0 (P-1) 0 (0,1) = true)
    (r : ℕ) (hr : 0 < r) (hlt : r < P) : ¬ P^3 ∣ wolstenholme r := by
  intro hd
  rw [wolstenholme,← tail_eq] at hd
  let x := rationalTail 0 r
  have hden : x.den.Coprime P := Nat.coprime_comm.mp (primeP.coprime_iff_not_dvd.mpr fun h =>
    Nat.not_coprime_of_dvd_of_dvd primeP.one_lt ((dvd_pow_self P (by decide : 3 ≠ 0)).trans hd) h x.reduced)
  have hx := rep_zero_of_num_dvd hd (hden.pow_right 3)
  have hu : AllUnits (P^3) 0 (P-1) := by
    simpa only [zero_mul] using units_block primeP 0 (P-1) 3 (Nat.sub_lt primeP.pos (by decide))
  have hz := rep_unique (rep_tail (P^3) 0 r (fun i hi hil => hu i hi (by omega))) hx
  have h := passes_sound (P^3) 1 0 0 (P-1) 0 (0,1) 0 (fits_initial _) hu ok r (by omega)
    (by simpa only [Nat.cast_one,one_mul,zero_add] using hz)
  omega

theorem no_cube_of_two_roots (primeP : P.Prime) (e f : ℕ)
    (blocks0 : (sweep (P^4) (P^2) (P-1) 0 (0,1)).1 = 0)
    (blocks1 : (sweep (P^4) (P^2) (P-1) P (0,1)).1 = 0)
    (roots : passes (P^2) 1 e f (P-1) 0 (0,1) = true)
    (cubes : passes (P^3) 1 0 0 (P-1) 0 (0,1) = true)
    (childrenE : passes (P^4) (P^2) 0 0 (P-1) (e*P) (initialState P e) = true)
    (childrenF : passes (P^4) (P^2) 0 0 (P-1) (f*P) (initialState P f) = true) :
    ∀ m, 0 < m → ¬ P^3 ∣ wolstenholme m := by
  apply OMA.R_oeis_a089026_R1.no_cube_of_two_digit_check primeP
  · exact no_first_cube primeP cubes
  · intro r hr hlt hd j hj
    have blank := blank_of_checks primeP blocks0 blocks1
    rcases square_roots_of_check primeP e f roots r hr hlt hd with rfl | rfl
    · exact child_of_check primeP blank _ hr hlt childrenE j hj
    · exact child_of_check primeP blank _ hr hlt childrenF j hj

end A089026TwoDigit
