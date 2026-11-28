import Counterexamples

namespace Periodic
open Lean.Grind
variable {K : Type} [Field K]

/-- Ascending coefficients, evaluated by Horner's rule. Trailing zeros are allowed. -/
def atPoint : List K → K → K
  | [], _ => 0
  | c :: p, t => c + t * atPoint p t

def addCoeffs : List K → List K → List K
  | [], q => q
  | p, [] => p
  | c :: p, d :: q => (c+d) :: addCoeffs p q

private theorem eval_add (p q : List K) (t : K) :
    atPoint (addCoeffs p q) t = atPoint p t + atPoint q t := by
  induction p generalizing q with
  | nil => simp [addCoeffs,atPoint,AddCommMonoid.zero_add]
  | cons c p ih =>
    cases q with
    | nil => simp [addCoeffs,atPoint,AddCommMonoid.add_zero]
    | cons d q => simp only [addCoeffs,atPoint,ih]; grind only

def timesScalar (b : K) (p : List K) := p.map (fun c => b*c)

private theorem eval_scale (b : K) (p : List K) (t : K) :
    atPoint (timesScalar b p) t = b*atPoint p t := by
  induction p with
  | nil => simp [timesScalar,atPoint,Semiring.mul_zero]
  | cons c p ih =>
    change b*c + t*atPoint (timesScalar b p) t = b*(c+t*atPoint p t)
    rw [ih]; grind only

def mulCoeffs : List K → List K → List K
  | [], _ => []
  | c :: p, q => addCoeffs (timesScalar c q) (0 :: mulCoeffs p q)

private theorem eval_mul (p q : List K) (t : K) :
    atPoint (mulCoeffs p q) t = atPoint p t * atPoint q t := by
  induction p with
  | nil => simp [mulCoeffs,atPoint,Semiring.zero_mul]
  | cons c p ih => simp only [mulCoeffs,eval_add,eval_scale,atPoint,ih]; grind only

def quotientAt (r : K) : List K → List K
  | [] => []
  | _ :: p => match p with
    | [] => []
    | b :: bs => atPoint (b::bs) r :: quotientAt r (b::bs)

private theorem quotient_size (r : K) (p : List K) :
    (quotientAt r p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    cases p with
    | nil => rfl
    | cons d ds => simp only [quotientAt,List.length_cons] at *; omega

private theorem remainder (r t : K) (p : List K) :
    atPoint p t - atPoint p r = (t-r)*atPoint (quotientAt r p) t := by
  induction p with
  | nil => simp only [quotientAt,atPoint]; grind only
  | cons c p ih =>
    cases p with
    | nil => simp only [quotientAt,atPoint]; grind only
    | cons d ds =>
      change (c+t*atPoint (d::ds) t)-(c+r*atPoint (d::ds) r) =
        (t-r)*(atPoint (d::ds) r+t*atPoint (quotientAt r (d::ds)) t)
      grind only

/-- A polynomial nonzero at one point has only finitely many roots. -/
theorem finite_roots (p : List K) (u : K) (hu : atPoint p u ≠ 0) :
    ∃ roots : List K, ∀ t, atPoint p t = 0 → t ∈ roots := by
  classical
  by_cases h : ∃ r, atPoint p r = 0
  · obtain ⟨r,hr⟩ := h
    have red := remainder r u p
    have hu' : atPoint (quotientAt r p) u ≠ 0 := by
      intro hz; rw [hr,hz] at red; grind only
    have hp : p.length > 0 := by cases p <;> simp_all [atPoint]
    have smaller : (quotientAt r p).length < p.length := by rw [quotient_size]; omega
    obtain ⟨roots,hh⟩ := finite_roots (quotientAt r p) u hu'
    refine ⟨r::roots, ?_⟩
    intro t ht
    by_cases he : t = r
    · simp [he]
    · have red' := remainder r t p
      have hz : atPoint (quotientAt r p) t = 0 := by grind only
      exact List.mem_cons_of_mem _ (hh t hz)
  · exact ⟨[],fun t ht => False.elim (h ⟨t,ht⟩)⟩
termination_by p.length

/-- Polynomial tests in the physical coordinates; subtraction is addition with coefficient -1. -/
inductive Test (K : Type) where
  | constant : K → Test K
  | coord : Site → Test K
  | add : Test K → Test K → Test K
  | mul : Test K → Test K → Test K

def Test.value (p : Test K) (x : Signal K) : K := match p with
  | .constant c => c
  | .coord i => x i
  | .add f g => f.value x + g.value x
  | .mul f g => f.value x * g.value x

def line (x y : Signal K) (t : K) : Signal K := fun i => x i + t*(y i-x i)

def Test.restrict (p : Test K) (x y : Signal K) : List K := match p with
  | .constant c => [c]
  | .coord i => [x i,y i-x i]
  | .add f g => addCoeffs (f.restrict x y) (g.restrict x y)
  | .mul f g => mulCoeffs (f.restrict x y) (g.restrict x y)

theorem eval_line (p : Test K) (x y : Signal K) (t : K) :
    atPoint (p.restrict x y) t = p.value (line x y t) := by
  induction p with
  | constant c => simp only [Test.restrict,Test.value,atPoint]; grind only
  | coord i => simp only [Test.restrict,Test.value,atPoint,line]; grind only
  | add _ _ ih jh => simp only [Test.restrict,Test.value,eval_add,ih,jh]
  | mul _ _ ih jh => simp only [Test.restrict,Test.value,eval_mul,ih,jh]

/-- Every nonempty principal open meets every other one on a coordinate space over an infinite field. -/
theorem opens_meet (infinite : ∀ xs : List K, ∃ t, t ∉ xs) (s : List Nat)
    (p q : Test K) (x y : Signal K) (hx : carried x s) (hy : carried y s)
    (hp : p.value x ≠ 0) (hq : q.value y ≠ 0) :
    ∃ z : Signal K, carried z s ∧ p.value z ≠ 0 ∧ q.value z ≠ 0 := by
  have start : line x y 0 = x := by funext i; unfold line; grind only
  have stop : line x y 1 = y := by funext i; unfold line; grind only
  obtain ⟨ps,hps⟩ := finite_roots (p.restrict x y) 0 (by rwa [eval_line,start])
  obtain ⟨qs,hqs⟩ := finite_roots (q.restrict x y) 1 (by rwa [eval_line,stop])
  obtain ⟨t,ht⟩ := infinite (ps++qs)
  refine ⟨line x y t,?_,?_,?_⟩
  · intro i hi; unfold line; rw [hx i hi,hy i hi]; grind only
  · intro h; rw [←eval_line] at h; exact ht (List.mem_append_left _ (hps t h))
  · intro h; rw [←eval_line] at h; exact ht (List.mem_append_right _ (hqs t h))

attribute [local instance] Semiring.natCast

/-- In characteristic zero, sufficiently large natural casts avoid any finite list. -/
theorem infinite_of_char_zero [IsCharP K 0] (xs : List K) : ∃ t, t ∉ xs := by
  suffices h : ∃ n : Nat, ∀ m ≥ n, (m : K) ∉ xs by
    obtain ⟨n,hn⟩ := h
    exact ⟨(n:K),hn n (Nat.le_refl n)⟩
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases h : ∃ j : Nat, (j:K) = a
    · obtain ⟨j,rfl⟩ := h
      refine ⟨max n (j+1),?_⟩
      intro m hm
      have ne : (m:K) ≠ (j:K) := by
        intro eq
        have e := (IsCharP.natCast_ext_iff (α := K) 0 (x:=m) (y:=j)).mp eq
        simp at e
        omega
      simpa [List.mem_cons] using And.intro ne (hn m (by omega))
    · refine ⟨n,?_⟩
      intro m hm
      have ne : (m:K) ≠ a := fun e => h ⟨m,e⟩
      simpa [List.mem_cons] using And.intro ne (hn m hm)

end Periodic
