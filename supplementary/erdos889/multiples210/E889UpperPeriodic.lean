import E889HighPanelPacking

/-! Consecutive integer bases form consecutive lanes of a periodic witness
table. For a fixed output coordinate, one packed scalar sum projects a whole
page of bases. -/
namespace Erdos889.UpperPeriodic
open HighPanel

theorem pack_split (R a b : ℕ) (f : ℕ → ℕ) :
    packVec R (a+b) f = packVec R a f + R^a*packVec R b (fun i => f (a+i)) := by
  induction a generalizing f with
  | zero => simp [packVec]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [packVec,ih, Nat.pow_succ]
    have e : (fun i => f ((a+i)+1)) = (fun i => f ((a+1)+i)) := by funext i; congr 1; omega
    rw [e]
    ring

theorem pack_lt {R : ℕ} (n : ℕ) (f : ℕ → ℕ) (fits : ∀ i, i<n → f i<R) :
    packVec R n f < R^n := by
  induction n generalizing f with
  | zero => simp [packVec]
  | succ n ih =>
    let tail := packVec R n (fun i => f (i+1))
    have lt : tail < R^n := ih _ (fun i h => fits _ (Nat.succ_lt_succ h))
    calc packVec R (n+1) f = f 0+R*tail := rfl
         _ < R+R*tail := Nat.add_lt_add_right (fits _ (Nat.zero_lt_succ n)) _
         _ = R*(tail+1) := by ring
         _ ≤ R*R^n := Nat.mul_le_mul_left _ lt
         _ = R^(n+1) := (pow_succ' R n).symm

def clip (w start len packed : ℕ) := (packed >>> (w*start)) % 2^(w*len)

theorem clip_pack (w start len after : ℕ) (f : ℕ → ℕ) (fits : ∀ i, f i<2^w) :
    clip w start len (packVec (2^w) (start+(len+after)) f) = packVec (2^w) len (fun i => f (start+i)) := by
  unfold clip
  rw [Nat.shiftRight_eq_div_pow,pow_mul,pow_mul,pack_split _ start,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (pack_lt _ _ (fun i _ => fits i)),
    Nat.zero_add,pack_split _ len,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (pack_lt _ _ (fun i _ => fits (start+i)))]

def repeatWord (R period word : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => word + R^period * repeatWord R period word k

theorem repeat_period (R q copies : ℕ) (v : ℕ → ℕ) :
    repeatWord R q (packVec R q (fun i => v (i%q))) copies =
      packVec R (q*copies) (fun i => v (i%q)) := by
  induction copies with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (q*k) q,pack_split _ q,repeatWord,ih]
    simp only [Nat.add_mod_left]

def page (w len start q word : ℕ) :=
  clip w (start%q) len (repeatWord (2^w) q word (len/q+2))

theorem page_eq (w len start q : ℕ) (pos : 0<q) (v : ℕ → ℕ) (fits : ∀ i, i<q → v i<2^w) :
    page w len start q (packVec (2^w) q (fun i => v (i%q))) =
      packVec (2^w) len (fun i => v ((start+i)%q)) := by
  unfold page
  rw [repeat_period]
  let tail := q*(len/q+2)-(start%q+len)
  have full : q*(len/q+2) = start%q+(len+tail) := by
    dsimp only [tail]
    have h := Nat.mod_add_div len q
    have h₁ := Nat.mod_lt len pos
    have h₂ := Nat.mod_lt start pos
    simp only [Nat.mul_add,Nat.mul_two]
    omega
  rw [full,clip_pack _ _ _ _ _ (fun i => fits _ (Nat.mod_lt _ pos))]
  simp only [Nat.mod_add_mod]

def projectPage {α : Type*} (w len start : ℕ) (rows : List α) (q period coefficient : α → ℕ) :=
  (rows.map (fun r => page w len start (q r) (period r) * coefficient r)).sum

private theorem pack_congr (R n : ℕ) (f g : ℕ → ℕ) (same : ∀ i, i<n → f i=g i) :
    packVec R n f = packVec R n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [packVec,packVec,same 0 (Nat.zero_lt_succ n),
      ih _ _ (fun i h => same (i+1) (Nat.succ_lt_succ h))]

theorem reconstruct_word (w n word : ℕ) (fits : word < (2^w)^n) :
    packVec (2^w) n (digit w word) = word := by
  induction n generalizing word with
  | zero =>
    simp only [pow_zero] at fits
    simp only [packVec]
    omega
  | succ n ih =>
    have shift : (fun i => digit w word (i+1)) = digit w (word/2^w) := by
      funext i
      unfold digit
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
        Nat.mul_succ,pow_add,Nat.mul_comm (2^(w*i))]
    have small : word / 2^w < (2^w)^n :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa only [pow_succ] using fits)
    rw [packVec,shift,ih _ small]
    simpa [digit] using Nat.mod_add_div word (2^w)

/-- A bounded shared period word supplies its own encoding proof. Its
individual digits can also be used by the discrete character verifier. -/
theorem encoded_word (w q word : ℕ) (fits : word < (2^w)^q) :
    word = packVec (2^w) q (fun i => digit w word (i%q)) := by
  calc word = packVec (2^w) q (digit w word) := (reconstruct_word _ _ _ fits).symm
       _ = _ := pack_congr _ _ _ _ (fun i h => by rw [Nat.mod_eq_of_lt h])

/-- Every lane is the actual integer row sum before reduction modulo the
character order. -/
theorem project_lane {α : Type*} (w len start : ℕ) (rows : List α) (q period coefficient : α → ℕ)
    (v : α → ℕ → ℕ) (positive : ∀ r∈rows, 0<q r) (fits : ∀ r∈rows, ∀ i, i<q r → v r i<2^w)
    (encoded : ∀ r∈rows, period r=packVec (2^w) (q r) (fun i => v r (i%q r)))
    (noCarry : ∀ i, i<len → (rows.map (fun r => v r ((start+i)%q r)*coefficient r)).sum < 2^w)
    {i : ℕ} (lim : i<len) : digit w (projectPage w len start rows q period coefficient) i =
      (rows.map (fun r => v r ((start+i)%q r)*coefficient r)).sum := by
  have eq : projectPage w len start rows q period coefficient =
      packVec (2^w) len (fun j => (rows.map fun r => v r ((start+j)%q r)*coefficient r).sum) := by
    unfold projectPage
    rw [←packed_dot (2^w) len rows (fun r j => v r ((start+j)%q r)) coefficient]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    rw [encoded r hr,page_eq _ _ _ _ (positive r hr) _ (fits r hr)]
  rw [eq]
  exact unpackVec _ _ _ noCarry lim

theorem upper_no_carry {ell m : ℕ} (geometry : (ell,m)∈[(5,140),(7,137),(11,134),(13,133),(17,132)]) :
    (m+1)*(ell-1)^2 ≤ 34048 ∧ 34048<2^16 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at geometry
  rcases geometry with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem upper_dot_fits {α : Type*} {ell a e : ℕ} (rows : List α) (v w : α → ℕ)
    (geometry : (ell,rows.length)∈[(5,140),(7,137),(11,134),(13,133),(17,132)])
    (values : ∀ r∈rows, v r < ell ∧ w r < ell) (ha : a<ell) (he : e<ell) :
    (rows.map (fun r => v r*w r)).sum+a*e < 2^16 := by
  have bound {x y : ℕ} (hx : x<ell) (hy : y<ell) : x*y ≤ (ell-1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hsum : (rows.map (fun r => v r*w r)).sum ≤ rows.length*(ell-1)^2 := by
    have h := List.sum_le_card_nsmul (rows.map (fun r => v r*w r)) ((ell-1)^2) (by
      intro x hx
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hx
      exact bound (values r mem).1 (values r mem).2)
    simpa using h
  have h := Nat.add_le_add hsum (bound ha he)
  rw [←Nat.succ_mul] at h
  exact (h.trans (upper_no_carry geometry).1).trans_lt (upper_no_carry geometry).2

/-- The same raw logarithm words certify the field characters and the
integer projection used by the panel's dictionary comparison. -/
theorem panel_page_lane (p : Panel) (j start len : ℕ) (width : p.logWidth=16)
    (positive : ∀ r∈p.rows.toList, 0<r.q)
    (bounded : ∀ r∈p.rows.toList, r.logs < (2^16)^r.q)
    (fits : ∀ i, i<len → naturalDot p (start+i) j < 2^16)
    {i : ℕ} (lim : i<len) :
    digit 16 (projectPage 16 len start p.rows.toList Row.q Row.logs (fun r => weight p r j)) i =
      naturalDot p (start+i) j := by
  have dot (t : ℕ) : (p.rows.toList.map (fun r =>
      digit 16 r.logs ((start+t)%r.q)*weight p r j)).sum = naturalDot p (start+t) j := by
    unfold naturalDot logAt
    simp only [width,Nat.mul_comm]
  rw [←dot i]
  apply project_lane 16 len start p.rows.toList Row.q Row.logs (fun r => weight p r j)
    (fun r => digit 16 r.logs) positive
  · intro r _ a _
    exact Nat.mod_lt _ (by decide)
  · exact fun r mem => encoded_word _ _ _ (bounded r mem)
  · intro t ht
    rw [dot t]
    exact fits t ht
  · exact lim

end Erdos889.UpperPeriodic
#print axioms Erdos889.UpperPeriodic.project_lane
#print axioms Erdos889.UpperPeriodic.upper_no_carry
#print axioms Erdos889.UpperPeriodic.upper_dot_fits
#print axioms Erdos889.UpperPeriodic.panel_page_lane
