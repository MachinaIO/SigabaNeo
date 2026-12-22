import PE.ExpLUT.Practical.IR.Graph

/-! Stage graphs. All links and uses of earlier results are checked by the type checker. -/
namespace ExpLUTIR
set_option autoImplicit false

namespace Expr
variable {Γ : List Ty} {a b c d e f g h i j : Ty}

def w0 : Expr (a :: Γ) a :=
  .var (.here)

def w1 : Expr (b :: a :: Γ) a :=
  .var (.prev (.here))

def w2 : Expr (c :: b :: a :: Γ) a :=
  .var (.prev (.prev (.here)))

def w3 : Expr (d :: c :: b :: a :: Γ) a :=
  .var (.prev (.prev (.prev (.here))))

def w4 : Expr (e :: d :: c :: b :: a :: Γ) a :=
  .var (.prev (.prev (.prev (.prev (.here)))))

def w5 : Expr (f :: e :: d :: c :: b :: a :: Γ) a :=
  .var (.prev (.prev (.prev (.prev (.prev (.here))))))

def w6 : Expr (g :: f :: e :: d :: c :: b :: a :: Γ) a :=
  .var (.prev (.prev (.prev (.prev (.prev (.prev (.here)))))))

def w7 : Expr (h :: g :: f :: e :: d :: c :: b :: a :: Γ) a :=
  .var (.prev (.prev (.prev (.prev (.prev (.prev (.prev (.here))))))))

def w8 : Expr (i :: h :: g :: f :: e :: d :: c :: b :: a :: Γ) a :=
  .var (.prev (.prev (.prev (.prev (.prev (.prev (.prev (.prev (.here)))))))))

def w9 : Expr (j :: i :: h :: g :: f :: e :: d :: c :: b :: a :: Γ) a :=
  .var (.prev (.prev (.prev (.prev (.prev (.prev (.prev (.prev (.prev (.here))))))))))
end Expr
open Expr
local infixr:40 " ⊗ₑ " => Expr.pair

/-- The same trap handle is used by the lift and the master output. -/
def setup : Body .setup :=
  .bind .trap .unit <|
  .bind .left .unit <|
  .bind .lift (w0 ⊗ₑ w1) <|
  .bind .message .unit <|
  .bind .initial .unit <|
  .bind .helpers .unit <|
  .bind .top .unit <|
  .bind .compact .unit <|
  .bind .publicKey (w5 ⊗ₑ w4 ⊗ₑ w3 ⊗ₑ w2 ⊗ₑ w1 ⊗ₑ w0) <|
  .ret (w0 ⊗ₑ w8)

/-- EvalPK is shared across the whole family of syndrome targets.
Admission is a predicate on the actual input trapdoor. -/
def keyGen : Body .keyGen :=
  .bind .admission w0.fst.snd <|
  .bind .evalPK (w1.fst.fst ⊗ₑ w1.snd) <|
  .bind .extension .unit <|
  .bind .targets (w3.fst ⊗ₑ w1 ⊗ₑ w0) <|
  .bind .samplePre w0 <|
  .bind .cutoff (w2 ⊗ₑ w0) <|
  .ret w0

/-- One secret feeds both the base encryption and the companion rows.
Noise groups have distinct fixed ranges. -/
def enc : Body .enc :=
  .bind .ternary .unit <|
  .bind .errA .unit <|
  .bind .errMsg .unit <|
  .bind .errInit .unit <|
  .bind .errH .unit <|
  .bind .errTop .unit <|
  .bind .errCompact .unit <|
  .bind .encrypt (w7 ⊗ₑ w6 ⊗ₑ w5 ⊗ₑ w4 ⊗ₑ w3 ⊗ₑ w2 ⊗ₑ w1 ⊗ₑ w0) <|
  .bind .companion (w8.fst ⊗ₑ w7 ⊗ₑ w0) <|
  .ret w0

def dec : Body .dec :=
  .bind .evalPK (w0.fst.fst ⊗ₑ w0.snd) <|
  .bind .evalCT (w1.fst.fst ⊗ₑ w1.fst.snd.snd ⊗ₑ w1.snd) <|
  .bind .extendCT (w2.fst.fst ⊗ₑ w2.fst.snd.snd ⊗ₑ w1 ⊗ₑ w0) <|
  .bind .inner (w3.fst.fst ⊗ₑ w3.fst.snd.snd ⊗ₑ w3.fst.snd.fst ⊗ₑ w0) <|
  .bind .decode w0 <|
  .ret w0

def program : (s : Stage) → Body s
  | .setup => setup
  | .keyGen => keyGen
  | .enc => enc
  | .dec => dec

end ExpLUTIR
