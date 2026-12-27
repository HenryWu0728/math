module
public import CKW.Indices

@[expose] public section
noncomputable section
namespace CKW.Profile
open scoped Classical
variable {F : Type*} [Field F]

/-- First nonzero ternary digit of j/m - 1, specified by congruence.
Only the class of u modulo three matters. -/
def Digit (m j s u : ℕ) : Prop :=
  ¬ 3 ∣ u ∧ j ≡ m*(1+3^s*u) [MOD 3^(s+1)]

def order (m j s : ℕ) (x : F) : ℕ :=
  if x^j=x^m then (if (x^m)^(3^s)=x^m then 3^s+1 else 3^s) else 1

def lead (m j s u : ℕ) (x y : F) : F :=
  let A := x^m
  let B := y^m
  let N : ℕ := 1+3^s*u
  if x^j=A then
    if s=0 then -(A*B)⁻¹ else
      let c := (u:F)*(A*B)⁻¹^(3^s)
      if A^(3^s)=A then -c else c*(A^(3^s)-A)
  else (N:F)*x^j*A⁻¹ + -((N:F)*y^j*B⁻¹)

def constant (m j s u l : ℕ) (x y : F) : F :=
  -((lead m j s u x y)⁻¹ ^ (3^(l+1))) * (x^j*y^j)^(3^l)

/-- A retained residue pair. Here k=l+1 and r is the second gap.
The last two arguments record h(d) and the common constant. -/
structure Entry (m d e l r : ℕ) (x y : F) (h : ℕ) (z : F) : Prop where
  dm : d ≠ m
  em : e ≠ m
  nx : x ≠ 0
  ny : y ≠ 0
  sm : 1+x^m+y^m = 0
  sd : 1+x^d+y^d = 0
  se : 1+x^e+y^e = 0
  test : ∃ s u t v : ℕ, Digit m d s u ∧ Digit m e t v ∧
    h = order m d s x ∧ h = 3^r * order m e t x ∧
    z = constant m d s u l x y ∧ z = constant m e t v (l+r) x y

end CKW.Profile
