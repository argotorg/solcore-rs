import Solcore.Prove.Load.Catalog

/-! Contract metadata from the SAIL document, beside the semantic program. -/

set_option autoImplicit false

namespace Solcore.Prove.Load

open Lean (Json)

structure ContractField where
  name : String
  type : TypeSystem.Ty
  /-- The generated function returning the field's storage reference. -/
  ref : Resolved.DeclarationId
  deriving Repr

/-- An entry of the writer's ABI dispatch surface. -/
structure ContractMethod where
  name : String
  function : Resolved.DeclarationId
  selector : String
  signature : String
  payable : Bool
  deriving Repr

/-- A fallback declared by the contract. -/
structure ContractFallback where
  function : Resolved.DeclarationId
  payable : Bool
  deriving Repr, BEq

structure ContractInfo where
  id : Resolved.DeclarationId
  /-- The fully qualified SAIL name. -/
  name : String
  fields : List ContractField
  constructor : Option Resolved.DeclarationId
  deploy : Resolved.DeclarationId
  runtime : Option Resolved.DeclarationId
  methods : List ContractMethod
  fallback : Option ContractFallback
  /-- Direct source functions in the contract, including internal methods. The source
  constructor has its own field above. -/
  sourceFunctions : List (String × Resolved.DeclarationId)
  deriving Repr

def ContractInfo.fieldIndex? (contract : ContractInfo) (name : String) : Option Nat :=
  contract.fields.findIdx? (·.name == name)

def ContractInfo.sourceFunction? (contract : ContractInfo) (name : String) :
    Option Resolved.DeclarationId :=
  contract.sourceFunctions.lookup name

def readContract (catalog : Catalog) (functions : Array Json) (fuel : Nat) (json : Json) :
    D ContractInfo := do
  if let some reason := field? json "refused" then
    refuse s!"refused by the writer: {← ofJson reason.getStr?}"
  let name ← stringField json "name"
  let id ← catalog.id .contract name
  let function := catalog.id .function
  let optionalFunction (key : String) := (field? json key).mapM fun value => do
    function (← ofJson value.getStr?)
  let fields ← (← arrayField json "fields").toList.mapM fun entry => do
    return { name := ← stringField entry "name"
             type := ← readType catalog (variablesOf id 0) fuel (← field entry "ty")
             ref := ← function (← stringField entry "ref") : ContractField }
  let methods ← (← arrayField json "methods").toList.mapM fun entry => do
    return { name := ← stringField entry "name"
             function := ← function (← stringField entry "function")
             selector := ← stringField entry "selector"
             signature := ← stringField entry "signature"
             payable := ← boolField entry "payable" : ContractMethod }
  let fallback ← (field? json "fallback").mapM fun entry => do
    unless entry.getObj?.isOk do
      bad "fallback must be an object with function and payable fields"
    return { function := ← function (← stringField entry "function")
             payable := ← boolField entry "payable" : ContractFallback }
  let constructor ← optionalFunction "constructor"
  let modulePath := (((name.splitOn ":").getLastD name).splitOn ".").dropLast
  let sourceFunctions ← functions.toList.filterMapM fun entry => do
    let full ← stringField entry "name"
    let some member := full.dropPrefix? (name ++ ".") | return none
    let some origin := (field? entry "origin").bind (field? · "source") | return none
    let sourceModule := (origin.getObjValAs? (List String) "module").toOption
    if member.contains '.' || sourceModule != some modulePath then
      return none
    let some signature := catalog.functions[full]? | return none
    if some signature.id = constructor then return none
    return some (member.toString, signature.id)
  return { id, name, fields, constructor, methods, fallback, sourceFunctions
           deploy := ← function (← stringField json "deploy")
           runtime := ← optionalFunction "runtime" }

end Solcore.Prove.Load
