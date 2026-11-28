import E889HighPanel
import E889ProjectiveSieve

/-! A packed order-five code is unchanged by scaling the represented field
vector. The finite arithmetic identities are independent of the panel data. -/
namespace Erdos889.HighPanel

instance prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

private def fst5 (xs : List ℕ) := (xs.find? (· != 0)).getD 0
private def inv5 (a : ℕ) := ((List.range 5).find? (fun t => t*a%5==1)).getD 0
private def numerical (xs : List ℕ) :=
  (xs.map (fun x => x*inv5 (fst5 xs)%5)).foldr (fun x n => x+5*n) 0

private theorem field5 (t x b : Fin 5) (nt : t.val≠0) :
    ((t.val*x.val%5)*inv5 (t.val*b.val%5))%5 = x.val*inv5 b.val%5 := by
  revert nt b x t
  decide +kernel

private theorem no_zero (t x : Fin 5) (nt : t.val≠0) (nx : x.val≠0) :
    t.val*x.val%5≠0 := by revert nx nt x t; decide +kernel

private theorem first_bound (xs : List ℕ) (bound : ∀ x∈xs, x<5) : fst5 xs <5 := by
  cases h : xs.find? (· != 0) with
  | none => simp [fst5,h]
  | some a => simpa [fst5,h] using bound a (List.mem_of_find?_eq_some h)

private theorem first_scale (t : Fin 5) (nt : t.val≠0) (xs : List ℕ) (bound : ∀ x∈xs, x<5) :
    fst5 (xs.map (fun x => t.val*x%5)) = t.val*fst5 xs%5 := by
  induction xs with
  | nil => simp [fst5]
  | cons x xs ih =>
    by_cases hx : x=0
    · subst x
      simpa [fst5] using ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    · have hn := no_zero t ⟨x,bound x List.mem_cons_self⟩ nt hx
      change t.val*x%5≠0 at hn
      simp [fst5,hx,hn]

private theorem numerical_scale (t : Fin 5) (nt : t.val≠0) (xs : List ℕ) (bound : ∀ x∈xs, x<5) :
    numerical (xs.map fun x => t.val*x%5) = numerical xs := by
  unfold numerical
  rw [first_scale t nt xs bound,List.map_map]
  apply congrArg (List.foldr (fun (x n : ℕ) => x+5*n) 0)
  apply List.map_congr_left
  intro x hx
  exact field5 t ⟨x,bound _ hx⟩ ⟨_,first_bound xs bound⟩ nt

def vector5 (p : Panel) (x : ℕ) (i : Fin p.dimensions) : ZMod 5 := digit p.laneWidth x i.val

theorem code_five_scale (p : Panel) (five : p.order=5) {x y : ℕ} {t : ZMod 5} (nt : t≠0)
    (ray : vector5 p x = t • vector5 p y) : code p x=code p y := by
  let ds (a : ℕ) := (List.range p.dimensions).map (fun j => digit p.laneWidth a j%5)
  have form (a : ℕ) : code p a = numerical (ds a) := by
    simp only [code,five,numerical,ds,inv5,fst5,List.foldr_map]
  rw [form,form]
  have lifted : ds x = (ds y).map (fun b => t.val*b%5) := by
    unfold ds
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    have eq := congrArg ZMod.val (congrFun ray ⟨j,List.mem_range.mp hj⟩)
    simpa only [Pi.smul_apply,smul_eq_mul,vector5,ZMod.val_mul,ZMod.val_natCast,Function.comp_apply] using eq
  rw [lifted]
  apply numerical_scale ⟨t.val,ZMod.val_lt _⟩ (fun h => nt ((ZMod.val_eq_zero t).mp h))
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.mod_lt _ (by decide)

private def firstField {K : Type*} [Field K] [DecidableEq K] : List K → K
  | [] => 0
  | x::xs => if x=0 then firstField xs else x

private theorem key_form {K : Type*} [Field K] [DecidableEq K] {d : ℕ} (v : Fin d → K) :
    ProjectiveSieve.key v = (firstField (List.ofFn v))⁻¹ • v := by
  unfold ProjectiveSieve.key
  congr 2
  generalize List.ofFn v = l
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases h : a=0
    · subst a
      change (if (0:K)=0 then _ else 0) = (if (0:K)=0 then _ else 0)
      simpa only [if_true] using ih
    · change (if a=0 then _ else a) = (if a=0 then _ else a)
      simp only [h,if_false]

private theorem firstField_ne {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
    (v : Fin d → K) (non : v≠0) : firstField (List.ofFn v)≠0 := by
  have zeros (xs : List K) (eq : firstField xs=0) : ∀ a∈xs, a=0 := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      by_cases h : a=0
      · subst a
        simpa using ih (by simpa [firstField] using eq)
      · simp [firstField,h] at eq
  intro h
  apply non
  funext i
  exact zeros _ h (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

private theorem key_ray {K : Type*} [Field K] [DecidableEq K] {d : ℕ} {u v : Fin d → K}
    (eq : ProjectiveSieve.key u=ProjectiveSieve.key v) : ∃ t : K, t≠0 ∧ u=t • v := by
  rw [key_form,key_form] at eq
  by_cases hu : u=0
  · subst u
    rw [smul_zero] at eq
    by_cases hv : v=0
    · exact ⟨1,one_ne_zero,by simp [hv]⟩
    · exact False.elim ((smul_ne_zero (inv_ne_zero (firstField_ne v hv)) hv) eq.symm)
  have a := firstField_ne u hu
  have hv : v≠0 := by
    intro h
    rw [h,smul_zero] at eq
    exact smul_ne_zero (inv_ne_zero a) hu eq
  have b := firstField_ne v hv
  refine ⟨_,mul_ne_zero a (inv_ne_zero b),?_⟩
  calc u = firstField (List.ofFn u) • ((firstField (List.ofFn u))⁻¹ • u) := by
         rw [smul_smul,mul_inv_cancel₀ a,one_smul]
       _ = _ := by rw [eq,smul_smul]

theorem key_ne_of_code_ne (p : Panel) (five : p.order=5) {x y : ℕ} (ne : code p x≠code p y) :
    ProjectiveSieve.key (vector5 p x) ≠ ProjectiveSieve.key (vector5 p y) := by
  intro h
  obtain ⟨t,nz,ray⟩ := key_ray h
  exact ne (code_five_scale p five nz ray)

private theorem code_zero (p : Panel) : code p 0=0 := by
  have z (xs : List ℕ) (inv : ℕ) : (xs.map (fun _ => (0:ℕ))).foldr (fun a n => a*inv%p.order+p.order*n) 0=0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.foldr_cons,ih,Nat.zero_mul,Nat.zero_mod,Nat.mul_zero,Nat.zero_add]
  unfold code
  simp only [digit,Nat.zero_shiftRight,Nat.zero_mod]
  exact z _ _

theorem vector_ne_zero (p : Panel) (five : p.order=5) {x : ℕ} (non : code p x≠0) : vector5 p x≠0 := by
  intro h
  have eq : vector5 p x = (1:ZMod 5) • vector5 p 0 := by
    rw [one_smul,h]
    funext i
    simp [vector5,digit]
  exact non ((code_five_scale p five (t:=(1:ZMod 5)) one_ne_zero eq).trans (code_zero p))

theorem key_ne_zero (p : Panel) (five : p.order=5) {x : ℕ} (non : code p x≠0) :
    ProjectiveSieve.key (vector5 p x) ≠ ProjectiveSieve.key (0 : Fin p.dimensions → ZMod 5) := by
  intro eq
  obtain ⟨t,_,ray⟩ := key_ray eq
  exact vector_ne_zero p five non (by simpa using ray)

/-- Equal projective keys differ by a nonzero scalar, in every field. -/
theorem ray_of_keys {K : Type*} [Field K] [DecidableEq K] {d : ℕ} {u v : Fin d → K}
    (h : ProjectiveSieve.key u=ProjectiveSieve.key v) : ∃ t : K, t≠0 ∧ u=t • v := key_ray h

theorem zero_code (p : Panel) : code p 0=0 := code_zero p

end Erdos889.HighPanel
#print axioms Erdos889.HighPanel.code_five_scale
#print axioms Erdos889.HighPanel.key_ne_of_code_ne
