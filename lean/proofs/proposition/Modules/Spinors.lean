import CounterexampleTree
import Mathlib.Analysis.Complex.Norm

open scoped BigOperators
open Complex

namespace GraphAmplitude

def coefficients : Fin 9 → ℤ × ℤ × ℤ × ℤ :=
  ![(-1,-1,1,-2),(1,1,-1,-1),(-2,1,2,-2),(0,-2,-1,0),(-1,-2,-1,-1),
    (-2,-2,0,2),(0,-2,2,2),(-2,0,-2,-2),(-2,0,2,-1)]

def uInt (i : Fin 9) : ℤ × ℤ := ((coefficients i).1,(coefficients i).2.1)
def vInt (i : Fin 9) : ℤ × ℤ := ((coefficients i).2.2.1,(coefficients i).2.2.2)

def normInt (i : Fin 9) : ℤ :=
  (uInt i).1^2+(uInt i).2^2+(vInt i).1^2+(vInt i).2^2

theorem normInt_pos (i : Fin 9) : 0<normInt i := by fin_cases i <;> decide

noncomputable section

def toC (p : ℤ × ℤ) : ℂ := ⟨p.1,p.2⟩
def raw (i : Fin 9) : ℂ × ℂ := (toC (uInt i),toC (vInt i))

def backward (z : ℂ × ℂ) : ℂ × ℂ := (-star z.2,star z.1)

def direction (i : Fin 9) : Fin 3 → ℝ :=
  let u := raw i |>.1
  let v := raw i |>.2
  let d : ℝ := normInt i
  ![2*(u.re*v.re+u.im*v.im)/d,2*(u.re*v.im-u.im*v.re)/d,
    (u.re^2+u.im^2-v.re^2-v.im^2)/d]

def config (d : Fin 9 → Fin 3 → ℝ) : Fin 10 → Fin 3 → ℝ :=
  ![0,d 0,d 1,d 1+d 2,d 1+d 3,d 1+d 3+d 4,d 1+d 2+d 5,
    d 1+d 2+d 6,d 1+d 2+d 6+d 7,d 1+d 2+d 5+d 8]

theorem config_diff (d : Fin 9 → Fin 3 → ℝ) (i : Fin 9) :
    config d i.succ-config d (parent i.succ)=d i := by
  fin_cases i <;> simp [config,parent]

theorem raw_norm (i : Fin 9) :
    normSq (raw i).1+normSq (raw i).2=(normInt i:ℝ) := by
  simp [raw,normSq_apply,toC,normInt]
  ring

theorem direction_norm (i : Fin 9) :
    direction i 0 ^ 2 + direction i 1 ^ 2 + direction i 2 ^ 2 = 1 := by
  have hd : (normInt i:ℝ) ≠ 0 := by exact_mod_cast (normInt_pos i).ne'
  have hnorm := raw_norm i
  simp only [normSq_apply] at hnorm
  simp [direction]
  field_simp
  rw [← hnorm]
  ring

def unit (i : Fin 9) : ℂ × ℂ :=
  let k : ℂ := Real.sqrt (normInt i)
  ((raw i).1/k,(raw i).2/k)

def IsSpinor (v : Fin 3 → ℝ) (z : ℂ × ℂ) : Prop :=
  let a : ℂ := v 0
  let b : ℂ := v 1
  let c : ℂ := v 2
  normSq z.1+normSq z.2=1 ∧ c*z.1+(a-I*b)*z.2=z.1 ∧
    (a+I*b)*z.1-c*z.2=z.2

theorem raw_eigen (i : Fin 9) :
    let a : ℂ := direction i 0
    let b : ℂ := direction i 1
    let c : ℂ := direction i 2
    c*(raw i).1+(a-I*b)*(raw i).2=(raw i).1 ∧
    (a+I*b)*(raw i).1-c*(raw i).2=(raw i).2 := by
  have hd : (normInt i:ℝ) ≠ 0 := by exact_mod_cast (normInt_pos i).ne'
  have hn := raw_norm i
  simp only [normSq_apply] at hn
  constructor <;> apply Complex.ext <;> simp [direction,pow_two,mul_re,mul_im,sub_re,sub_im]
  all_goals field_simp
  all_goals rw [←hn]
  all_goals ring

theorem unit_spinor (i : Fin 9) : IsSpinor (direction i) (unit i) := by
  have hp : 0 < (normInt i : ℝ) := by exact_mod_cast normInt_pos i
  have hs : normSq (Real.sqrt (normInt i : ℝ) : ℂ) = (normInt i:ℝ) := by
    rw [normSq_ofReal,←pow_two,Real.sq_sqrt hp.le]
  obtain ⟨h₁,h₂⟩ := raw_eigen i
  refine ⟨?_,?_,?_⟩
  · simp only [unit,normSq_div,hs,←add_div,raw_norm]
    exact div_self hp.ne'
  · dsimp [unit]
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,h₁]
  · dsimp [unit]
    rw [←mul_div_assoc,←mul_div_assoc,←sub_div,h₂]

theorem backward_spinor {v : Fin 3 → ℝ} {z : ℂ × ℂ} (h : IsSpinor v z) :
    IsSpinor (-v) (backward z) := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  refine ⟨?_,?_,?_⟩
  · simpa [backward,Complex.star_def,add_comm] using h₀
  · have he := congrArg star h₂
    simp at he
    simp [backward]
    linear_combination -he
  · have he := congrArg star h₁
    simp at he
    simp [backward]
    linear_combination he

end
end GraphAmplitude
