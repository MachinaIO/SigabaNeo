import PE.ExpLUT.Practical.PackedRing.Geometry

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
def shared (high : Bool) (b : ℕ) (x : Row) : Row := fun i => x (address high b i)

def devicePair (m : ℕ) (inv : Bool) (e u v : ℕ) :=
  let w := twiddle m (if inv then 65536-e else e)
  let y := if inv then v else mul32 m v w
  let a := plus m u y
  let r := minus m u y
  (a,if inv then mul32 m r w else r)

theorem device_pair (inv : Bool) (d g u v : ℕ) :
    devicePair m inv (exponent d g) u v =
      (if inv then joinC else splitC) m d g u v := by
  cases inv <;> simp only [devicePair,joinC,splitC,wt,Bool.false_eq_true,ite_false,ite_true]

def butterfly (m : ℕ) (inv high : Bool) (b l : ℕ) (x : Row) (j : ℕ) :=
  let h := localLog high l
  let k := lowIndex h j
  let e := gpuExponent high b l k
  devicePair m inv e (x k) (x (k+2^h))

def gpuStage (m : ℕ) (inv high : Bool) (b l : ℕ) (x : Row) : Row := fun i =>
  let h := localLog high l
  let j := thread h i
  let z := butterfly m inv high b l x j
  if i = lowIndex h j then z.1 else z.2

def Cache (high : Bool) (b : ℕ) (a x : Row) := ∀ i < 2048, a i = x (address high b i)

variable {l : ℕ} {high : Bool} {x y : Row}

theorem butterfly_pair (inv : Bool) (hb : b < 16) (hl : l < levels high)
    (hx : Cache high b y x) (hj : j < 1024) :
    let k := lowIndex (localLog high l) j
    let v := shared high b (layer m (globalLog high l) inv x)
    butterfly m inv high b l y j = (v k,v (k+2^localLog high l)) := by
  let k := lowIndex (localLog high l) j
  let s := globalLog high l
  let i := address high b k
  have hp := pair_index (logs hl).1 hj
  obtain ⟨hg,he,hd⟩ := group_index hl hb hp.1 hp.2.2.1
  have hw := (gpu_exp hl hg).1
  have hm := Nat.mod_lt i (by positivity : 0 < 2^s)
  have hu := layer_pair (m := m) x inv (group high b l k) hm
  change i = base s (group high b l k) + i%2^s at he
  rw [← he] at hu
  change butterfly m inv high b l y j =
    (layer m s inv x i, layer m s inv x (address high b (k+2^localLog high l)))
  rw [hd,hu]
  simp only [butterfly]
  rw [hx _ hp.1,hx _ hp.2.1,hd,hw]
  exact device_pair _ _ _ _ _

theorem cache_stage (inv : Bool) (hb : b < 16) (hl : l < levels high)
    (hx : Cache high b y x) :
    Cache high b (gpuStage m inv high b l y) (layer m (globalLog high l) inv x) := by
  intro i hi
  obtain ⟨hj,he⟩ := pair_owner (logs hl).1 hi
  rw [gpuStage]
  rw [butterfly_pair inv hb hl hx hj]
  split
  · rename_i hh;exact congrArg (shared high b (layer m (globalLog high l) inv x)) hh.symm
  · rename_i hh;exact congrArg (shared high b (layer m (globalLog high l) inv x))
      (he.resolve_left hh).symm

/-- A step consumes the complete previous shared row. In the forward pass
the largest local span is first. Inverse launches use the opposite order. -/
def sharedCT (m : ℕ) (high : Bool) (b : ℕ) : ℕ → Row → Row
  | 0,x => x
  | l+1,x => sharedCT m high b l (gpuStage m false high b l x)
def sharedGS (m : ℕ) (high : Bool) (b : ℕ) : ℕ → Row → Row
  | 0,x => x
  | l+1,x => gpuStage m true high b l (sharedGS m high b l x)

def first (m : ℕ) (x : Row) : Row := fun i =>
  let o := owner true i
  sharedCT m true o.1 7 (shared true o.1 x) o.2

def upperCT (m : ℕ) : ℕ → Row → Row
  | 0,x => x
  | l+1,x => upperCT m l (layer m (l+8) false x)

theorem upper_ct (hb : b < 16) (hl : l ≤ 7) (hx : Cache true b y x) :
    Cache true b (sharedCT m true b l y) (upperCT m l x) := by
  induction l generalizing y x with
  | zero => exact hx
  | succ l ih => exact ih (by omega) (cache_stage false hb (l := l) hl hx)

theorem upper_run (l : ℕ) (x : Row) :
    runCT m 8 (upperCT m l x) = runCT m (l+8) x := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih => rw [upperCT,ih,show l+1+8=l+8+1 by omega];rfl

theorem low_ct (hb : b < 16) (hl : l ≤ 8) (hx : Cache false b y x) :
    Cache false b (sharedCT m false b l y) (runCT m l x) := by
  induction l generalizing y x with
  | zero => exact hx
  | succ l ih => exact ih (by omega) (cache_stage false hb (l := l) hl hx)

theorem cache_gs (hb : b < 16) (hl : l ≤ levels high)
    (hx : Cache high b y (runGS m (globalLog high 0) x)) :
    Cache high b (sharedGS m high b l y) (runGS m (globalLog high l) x) := by
  induction l with
  | zero => exact hx
  | succ l ih =>
    rw [sharedGS,show globalLog high (l+1)=globalLog high l+1 by unfold globalLog;omega,runGS]
    exact cache_stage true hb hl (ih (by omega))

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing
