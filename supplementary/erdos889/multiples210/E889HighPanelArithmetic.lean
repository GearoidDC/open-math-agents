import E889HighPanelLinear
import E889BandClosure

/-! The numeric normalization and packed field matrix work at every prime
order. Each order supplies only the finite inverse and nonzero product laws. -/
namespace Erdos889.HighPanel.Arithmetic

def inverse (ell a : ℕ) := ((List.range ell).find? (fun t => t*a%ell==1)).getD 0

class Laws (ell : ℕ) : Prop where
  ratio : ∀ t x b : Fin ell, t.val≠0 → ((t.val*x.val%ell)*inverse ell (t.val*b.val%ell))%ell = x.val*inverse ell b.val%ell
  unit : ∀ t x : Fin ell, t.val≠0 → x.val≠0 → t.val*x.val%ell≠0

private def firstEntry (xs : List ℕ) := (xs.find? (· != 0)).getD 0
private def numerical (ell : ℕ) (xs : List ℕ) :=
  (xs.map (fun x => x*inverse ell (firstEntry xs)%ell)).foldr (fun x n => x+ell*n) 0

private theorem first_bound {ell : ℕ} (positive : 0<ell) (xs : List ℕ) (bound : ∀ x∈xs, x<ell) : firstEntry xs < ell := by
  cases h : xs.find? (· != 0) with
  | none => simpa [firstEntry,h] using positive
  | some a => simpa [firstEntry,h] using bound a (List.mem_of_find?_eq_some h)

private theorem first_scale {ell : ℕ} [Laws ell] (t : Fin ell) (nt : t.val≠0) (xs : List ℕ) (bound : ∀ x∈xs, x<ell) :
    firstEntry (xs.map (fun x => t.val*x%ell)) = t.val*firstEntry xs%ell := by
  induction xs with
  | nil => simp [firstEntry]
  | cons x xs ih =>
    by_cases hx : x=0
    · subst x
      simpa [firstEntry] using ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    · have hn := Laws.unit t ⟨x,bound x List.mem_cons_self⟩ nt hx
      change t.val*x%ell≠0 at hn
      simp [firstEntry,hx,hn]

private theorem numerical_scale {ell : ℕ} [Laws ell] (pos : 0<ell) (t : Fin ell) (nt : t.val≠0)
    (xs : List ℕ) (bound : ∀ x∈xs, x<ell) : numerical ell (xs.map fun x => t.val*x%ell) = numerical ell xs := by
  unfold numerical
  rw [first_scale t nt xs bound,List.map_map]
  apply congrArg (List.foldr (fun (x n : ℕ) => x+ell*n) 0)
  apply List.map_congr_left
  intro x hx
  exact Laws.ratio t ⟨x,bound _ hx⟩ ⟨_,first_bound pos xs bound⟩ nt

def vector (ell : ℕ) (p : Panel) (x : ℕ) (i : Fin p.dimensions) : ZMod ell := digit p.laneWidth x i.val

theorem scale {ell : ℕ} [Fact ell.Prime] [Laws ell] (p : Panel) (order : p.order=ell)
    {x y : ℕ} {t : ZMod ell} (nt : t≠0) (ray : vector ell p x=t • vector ell p y) : code p x=code p y := by
  let ds (a : ℕ) := (List.range p.dimensions).map (fun j => digit p.laneWidth a j%ell)
  have form (a : ℕ) : code p a = numerical ell (ds a) := by
    simp only [code,order,numerical,ds,inverse,firstEntry,List.foldr_map]
  rw [form,form]
  have lifted : ds x = (ds y).map (fun b => t.val*b%ell) := by
    unfold ds
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    have eq := congrArg ZMod.val (congrFun ray ⟨j,List.mem_range.mp hj⟩)
    simpa only [Pi.smul_apply,smul_eq_mul,vector,ZMod.val_mul,ZMod.val_natCast,Function.comp_apply] using eq
  rw [lifted]
  have pos := (Fact.out : Nat.Prime ell).pos
  apply numerical_scale pos ⟨t.val,ZMod.val_lt _⟩ (fun h => nt ((ZMod.val_eq_zero t).mp h))
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.mod_lt _ pos

theorem different {ell : ℕ} [Fact ell.Prime] [Laws ell] (p : Panel) (order : p.order=ell) {x y : ℕ} (ne : code p x≠code p y) :
    ProjectiveSieve.key (vector ell p x) ≠ ProjectiveSieve.key (vector ell p y) := by
  intro eq
  obtain ⟨t,nz,ray⟩ := ray_of_keys eq
  exact ne (scale p order nz ray)

theorem nonzero {ell : ℕ} [Fact ell.Prime] [Laws ell] (p : Panel) (order : p.order=ell) {x : ℕ} (non : code p x≠0) : vector ell p x≠0 := by
  intro h
  have eq : vector ell p x = (1:ZMod ell) • vector ell p 0 := by
    rw [one_smul,h]
    funext i
    simp [vector,digit]
  exact non ((scale p order (t:=(1:ZMod ell)) one_ne_zero eq).trans (zero_code p))

theorem key_nonzero {ell : ℕ} [Fact ell.Prime] [Laws ell] (p : Panel) (order : p.order=ell) {x : ℕ} (non : code p x≠0) :
    ProjectiveSieve.key (vector ell p x) ≠ ProjectiveSieve.key (0 : Fin p.dimensions → ZMod ell) := by
  intro eq
  obtain ⟨t,_,ray⟩ := ray_of_keys eq
  exact nonzero p order non (by simpa using ray)

def raw (ell : ℕ) (p : Panel) (b : ℕ) (j : Fin p.rows.size) : ZMod ell := logAt p p.rows[j] b

def transform (ell : ℕ) (p : Panel) : (Fin p.rows.size → ZMod ell) →ₗ[ZMod ell] (Fin p.dimensions → ZMod ell) where
  toFun v i := ∑ j, (weight p p.rows[j] i.val : ZMod ell)*v j
  map_add' u v := by funext i; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by funext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]; congr 1; ext; ring

theorem to_vector (ell : ℕ) (p : Panel) (b : ℕ)
    (lanes : ∀ i : Fin p.dimensions, digit p.laneWidth (projected p b) i.val = naturalDot p b i.val) :
    transform ell p (raw ell p b) = vector ell p (projected p b) := by
  funext i
  change (∑ j : Fin p.rows.size, (weight p p.rows[j] i.val : ZMod ell) * (logAt p p.rows[j] b : ZMod ell)) = _
  rw [vector,lanes,dot_sum,Nat.cast_sum]
  simp only [Nat.cast_mul]

theorem error_row (ell : ℕ) [Fact ell.Prime] (p : Panel) (unique : Function.Injective (moduli p)) (j : Fin p.rows.size) :
    transform ell p (ProjectiveSieve.errorColumn (K:=ZMod ell) (moduli p) (moduli p j)) = vector ell p p.rows[j].weights := by
  funext i
  change (∑ k : Fin p.rows.size, (weight p p.rows[k] i.val : ZMod ell) * (if moduli p k=moduli p j then 1 else 0)) = _
  simp only [unique.eq_iff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

theorem error_absent (ell : ℕ) [Fact ell.Prime] (p : Panel) (r : ℕ) (absent : ∀ j, moduli p j≠r) :
    transform ell p (ProjectiveSieve.errorColumn (K:=ZMod ell) (moduli p) r) = 0 := by
  have eq : ProjectiveSieve.errorColumn (K:=ZMod ell) (moduli p) r = 0 := by
    funext j
    simp [ProjectiveSieve.errorColumn,absent j]
  rw [eq,map_zero]

/-- Specializing a validated panel to any first hit in the lower band needs
the same support reduction at every character order. -/
theorem lower_divisibility {ell : ℕ} [Fact ell.Prime] (P : ProjectiveSieve.Panel ell 151 6500 23087)
    {n p k : ℕ} (sol : v_l 1 n=1) (pp : p.Prime) (lo : 6500<p) (hi : p≤23087)
    (kp : 0<k) (kl : k<p) (hit : p∣n+k) (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) :
    ell ∣ (n+k).factorization p := by
  have sx : (n+k).primeFactors=insert p k.primeFactors := by
    rw [SecondMissing.recursive_support sol pp kp kl hit]
    congr 1
    ext b
    simp only [Finset.mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨le,pb⟩,dv⟩
      exact ⟨pb,(Nat.dvd_add_iff_right (prior b pb (le.trans_lt kl))).mpr dv,kp.ne'⟩
    · rintro ⟨pb,dv,_⟩
      have le := Nat.le_of_dvd kp dv
      exact ⟨⟨le,pb⟩,dvd_add (prior b pb (le.trans_lt kl)) dv⟩
  obtain ⟨r,rp,cut,less,cover⟩ := ProjectiveSieve.cover_offset (u:=151) (r₀:=157)
    kp kl hi (by decide) (by decide) (by decide) (by omega)
  exact P.forces pp lo hi rp cut less kp kl sx cover prior

end Erdos889.HighPanel.Arithmetic
#print axioms Erdos889.HighPanel.Arithmetic.different
