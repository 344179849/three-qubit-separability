import Cut
namespace Rank15
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
def cert5 : List Packet := [
  ⟨(fun i => if i=4 then 2 else 0),(fun i => if i=0 then -1 else 0),(fun i => if i=10 then 1 else 0),(fun i => if i=8 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=4 then 2 else 0),(fun i => if i=5 then -1 else 0),(fun i => if i=0 then 1 else 0),(fun i => if i=8 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -2 else 0),(fun i => if i=8 then 1 else 0),(fun i => if i=10 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=4 then -2 else 0),(fun i => if i=2 then 1 else 0),(fun i => if i=10 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=5 then -2 else 0),(fun i => if i=0 then 1 else 0),(fun i => if i=10 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=0 then 2 else 0),(fun i => if i=1 then -2 else 0),(fun i => if i=2 then 1 else 0),(fun i => if i=10 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=1 then 2 else 0),(fun i => if i=5 then -2 else 0),(fun i => if i=0 then 1 else 0),(fun i => if i=8 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=4 then 2 else 0),(fun i => if i=5 then -2 else 0),(fun i => if i=0 then 1 else 0),(fun i => if i=2 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=5 then 2 else 0),(fun i => if i=1 then -2 else 0),(fun i => if i=2 then 1 else 0),(fun i => if i=0 then 1 else 0),20,false⟩,
  ⟨(fun i => if i=1 then -2 else if i=4 then 3 else 0),(fun _ => 0),(fun i => if i=2 then -1 else if i=8 then -2 else 0),(fun _ => 0),3,false⟩,
  ⟨(fun i => if i=1 then -1 else if i=4 then -1 else 0),(fun _ => 0),(fun i => if i=2 then -3 else if i=8 then 4 else 0),(fun _ => 0),2,false⟩,
  ⟨(fun i => if i=1 then -1 else 0),(fun i => if i=4 then -1 else 0),(fun i => if i=2 then -2 else if i=8 then 2 else 0),(fun i => if i=2 then -1 else if i=8 then 2 else 0),10,true⟩,
  ⟨(fun i => if i=1 then -1 else 0),(fun _ => 0),(fun i => if i=2 then -2 else if i=8 then 2 else 0),(fun _ => 0),5,false⟩,
  ⟨(fun i => if i=1 then -1 else if i=4 then 1 else 0),(fun _ => 0),(fun i => if i=2 then -1 else 0),(fun _ => 0),80,false⟩,
  ⟨(fun i => if i=4 then -1 else 0),(fun _ => 0),(fun i => if i=2 then -1 else if i=8 then 2 else 0),(fun _ => 0),5,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=0 then 1 else 0),(fun _ => 0),340,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=0 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=2 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=4 then 1 else 0),(fun _ => 0),(fun i => if i=0 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=5 then 1 else 0),(fun _ => 0),(fun i => if i=2 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=0 then 1 else 0),(fun _ => 0),(fun i => if i=8 then 1 else 0),(fun _ => 0),320,false⟩,
  ⟨(fun i => if i=1 then 1 else 0),(fun _ => 0),(fun i => if i=10 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=5 then 1 else 0),(fun _ => 0),(fun i => if i=8 then 1 else 0),(fun _ => 0),320,false⟩,
  ⟨(fun i => if i=4 then 1 else 0),(fun _ => 0),(fun i => if i=10 then 1 else 0),(fun _ => 0),260,false⟩,
  ⟨(fun i => if i=5 then 1 else 0),(fun _ => 0),(fun i => if i=10 then 1 else 0),(fun _ => 0),340,false⟩]
theorem cut5 : cutSep 5 K := by
  apply from_cert 5 cert5
  intro i j
  fin_cases i <;> fin_cases j <;> decide
end Rank15
