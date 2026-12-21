import PE.ExpLUT.Practical.PackedEval.Mac

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- The rectangle kernel collects 30 lanes for each operand, with
independent left parents and right columns. -/
def rows30 (x : ℕ → ℕ → Buffer) := store false fun a => x (a/30) (a%30)
def rows60 (x : ℕ → ℕ → Buffer) := store false fun a => x (a/60) (a%60)

theorem execute_rect (x y v : ℕ → ℕ → Buffer) (b : ℕ)
    (hj : j<60) (hm : m ∈ towers false) (hi : i<N) :
    read false (rectangle (rows30 x) (rows30 y) (rows60 v)) (b*60+j) m i =
      batch (fun k : Fin 30 => x b k) (fun k => y j k) (v b j) m i := by
  have h (z : ℕ → ℕ → Buffer) (a : ℕ) (k : Fin 30) :
      read false (rows30 z) (a*30+k) m i = z a k m i := by
    unfold rows30
    rw [read_store _ _ hm hi,show (a*30+k.val)/30=a by omega,
      show (a*30+k.val)%30=k.val by omega]
  rw [rectangle,read_store _ _ hm hi,show (b*60+j)/60=b by omega,
    show (b*60+j)%60=j by omega]
  simp only [batch,h,rows60,read_store _ _ hm hi,show (b*60+j)/60=b by omega,
    show (b*60+j)%60=j by omega]

def loRect (X : Grid) (r a : ℕ) (y : RowBuf) (v : ℕ → ℕ → Buffer) :=
  rectangle (rows30 fun b k => X r b (a+k)) (rows30 fun j k => ntt (digits (y j) k))
    (rows60 v)

def hiRect (X : Grid) (k : ℕ) (y : RowBuf) (v : ℕ → ℕ → Buffer) :=
  rectangle (rows30 fun b d => ntt (digits (coeff X (k%2) b (k/2)) d))
    (rows30 fun j d => ntt (project (y j) (some d))) (rows60 v)

theorem lo_rect (X : Grid) (r a : ℕ) (y : RowBuf) (v : ℕ → ℕ → Buffer)
    (b : ℕ) (hj : j<60) (hm : m ∈ towers false) (hi : i<N) :
    read false (loRect X r a y v) (b*60+j) m i =
      lowMac (X r b) a (y j) (v b j) m i :=
  execute_rect (fun b k => X r b (a+k)) (fun j k => ntt (digits (y j) k)) v b hj hm hi

theorem hi_rect (X : Grid) (k : ℕ) (y : RowBuf) (v : ℕ → ℕ → Buffer)
    (b : ℕ) (hj : j<60) (hm : m ∈ towers false) (hi : i<N) :
    read false (hiRect X k y v) (b*60+j) m i =
      upperMac (coeff X (k%2) b (k/2)) (y j) (v b j) m i :=
  execute_rect (fun b d => ntt (digits (coeff X (k%2) b (k/2)) d))
    (fun j d => ntt (project (y j) (some d))) v b hj hm hi

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
