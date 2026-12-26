module

public import MSW.OddEightPower

@[expose] public section

/-!
Trace recurrence for the normalized cubic W³-3W²+(4+z)W-1.
The integer coefficient lists are evaluated inside Lean's kernel.
-/
noncomputable section
namespace MSW.Place.Eight
variable {R : Type*} [CommRing R]

def trc (a b c : R) (n : ℕ) := a^n+b^n+c^n

def eval (z : R) : List ℤ → R
  | [] => 0
  | i::t => i+z*eval z t

private def sum : List ℤ → List ℤ → List ℤ
  | [],v => v
  | u,[] => u
  | x::u,y::v => (x+y)::sum u v

private def scale (n : ℤ) (u : List ℤ) := u.map (n*·)

private theorem eval_sum (z : R) (u v : List ℤ) :
    eval z (sum u v) = eval z u+eval z v := by
  induction u generalizing v with
  | nil => simp [sum,eval]
  | cons i t ih =>
    cases v with
    | nil => simp [sum,eval]
    | cons j s =>
      rw [sum,eval,ih,eval,eval,Int.cast_add]
      ring

private theorem eval_scale (z : R) (n : ℤ) (u : List ℤ) :
    eval z (scale n u) = n*eval z u := by
  induction u with
  | nil => simp [scale,eval]
  | cons i t ih =>
    rw [show scale n (i::t)=(n*i)::scale n t from rfl,eval,ih,eval,Int.cast_mul]
    ring

private def rows : ℕ → List ℤ × List ℤ × List ℤ
  | 0 => ([3],[3],[1,-2])
  | n+1 =>
    let (a,b,c) := rows n
    (b,c,sum (sum (scale 3 c) a) (sum (scale (-4) b) (0::scale (-1) b)))

private def coeff (n : ℕ) := (rows n).1

structure Cubic (a b c z : R) : Prop where
  s : a+b+c=3
  p : a*b+b*c+c*a=4+z
  q : a*b*c=1

variable {a b c z : R}

private theorem Cubic.step (g : Cubic a b c z) (n : ℕ) :
    trc a b c (n+3)=3*trc a b c (n+2)-(4+z)*trc a b c (n+1)+trc a b c n := by
  rw [←g.s,←g.p]
  unfold trc
  simp only [pow_add,pow_one]
  linear_combination (a^n+b^n+c^n)*g.q

private theorem Cubic.poly (g : Cubic a b c z) (n : ℕ) :
    trc a b c n = eval z (coeff n) := by
  suffices trc a b c n = eval z (rows n).1 ∧ trc a b c (n+1) = eval z (rows n).2.1 ∧
      trc a b c (n+2) = eval z (rows n).2.2 from this.1
  induction n with
  | zero =>
    simp only [rows,eval,trc,Nat.zero_add,pow_zero,pow_one]
    push_cast
    refine ⟨by ring,by linear_combination g.s,?_⟩
    linear_combination (a+b+c+3)*g.s-2*g.p
  | succ n ih =>
    obtain ⟨u,v,w⟩ := ih
    simp only [rows]
    refine ⟨v,w,?_⟩
    rw [g.step n,w,v,u]
    simp only [eval_sum,eval_scale,eval]
    push_cast
    ring

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
theorem Cubic.h6 (g : Cubic a b c z) : trc a b c 6 = eval z
    [-26, 30, 57, -2] := by
  exact (g.poly _).trans (congrArg (eval z) (by decide +kernel))

theorem Cubic.h28 (g : Cubic a b c z) : trc a b c 28 = eval z
    [7913411, -41345024, -458112256, -1079556520, -532074620, 1160898956, 1447952478, 130266480, -398682417, -55249348, 42991564, -4854472, 170261, -1652, 2] := by
  exact (g.poly _).trans (congrArg (eval z) (by decide +kernel))

theorem Cubic.h29 (g : Cubic a b c z) : trc a b c 29 = eval z
    [-9148685, -225989576, -977736102, -1142477330, 1323600745, 3941829060, 2184907821, -1056400806, -1079050212, 75139377, 124924866, -23290683, 1288963, -22562, 87] := by
  exact (g.poly _).trans (congrArg (eval z) (by decide +kernel))

theorem Cubic.h34 (g : Cubic a b c z) : trc a b c 34 = eval z
    [379541134, 5476929338, 19809368167, 8436790022, -86848906502, -178228526116, -83294640665, 97487260172, 104821893376, 1064767494, -24408920841, -1052434266, 2344010864, -362277548, 19759763, -401336, 2465, -2] := by
  exact (g.poly _).trans (congrArg (eval z) (by decide +kernel))

theorem Cubic.h56 (g : Cubic a b c z) : trc a b c 56 = eval z
    [-113418284279037, -2710980628102656, -16892584301693184, -18606354456990496, 194125714836247376, 873444189673734672, 1323290532658686760, -329231134048082912, -3847682713742793828, -4668711056045193360, -247996252752875172, 4051338037116355440, 2866230808031662526, -592915033540100656, -1306347530237354400, -160721712307567936, 257239039570512839, 41516425207510344, -32016851993546364, -842250513338304, 2248234472234940, -434926989462840, 38383942032240, -1795493831040, 45190328365, -582362144, 3398220, -6832, 2] := by
  exact (g.poly _).trans (congrArg (eval z) (by decide +kernel))

theorem Cubic.h57 (g : Cubic a b c z) : trc a b c 57 = eval z
    [-308496277855581, -4180027318700688, -9556935136158780, 91260675087570780, 622662935505126750, 1420974207551941776, 372728131862893494, -4599324780148115208, -9082993025405448324, -4388052256791679835, 7013773390967456685, 10491324204276730347, 2329191669599235779, -4372125251825632998, -2688526327249154460, 585462472748445118, 726036843982181220, -41747296664080098, -96067000618257509, 10800961601340750, 5593686066964275, -1655423040639775, 190830251341950, -11403994909125, 371438797600, -6440313321, 54645273, -189183, 171] := by
  exact (g.poly _).trans (congrArg (eval z) (by decide +kernel))

theorem Cubic.h62 (g : Cubic a b c z) : trc a b c 62 = eval z
    [5292080098076278, 51745344366400150, -131849514582463803, -3387518387010161154, -15882422141422860660, -25789332179186567544, 31707394408211329318, 201140942605134599080, 304676349562234992885, 37984801644019982630, -458046751612996273057, -541928905504504805784, -45942582190291238361, 351789706131038874132, 216918778190145772515, -56893081269219959150, -87345365740846663952, -3502704252058461354, 16508259885824801788, 1123741618050555550, -1932624673487417520, 90129602105772240, 113807349006805650, -28024644143413800, 3030098622248475, -178871443958610, 6021740723157, -113753817876, 1131987537, -5209860, 8401, -2] := by
  exact (g.poly _).trans (congrArg (eval z) (by decide +kernel))

end MSW.Place.Eight
