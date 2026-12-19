import Solcore.Frontend.ProgramImports

set_option autoImplicit false

namespace Solcore.Frontend

/-- Source-owned types used by the language. An item's defining module and
declaration determine its identity across imports and re-exports. -/
inductive SourceTypeItem where
  | fixed (type : TypeSystem.FixedInteger)
  | proxy | mapping | storage | memory | calldata | returndata
  | array | dynArray | arraySlice | memref | string
  deriving Repr, DecidableEq

namespace SourceTypeItem

def name : SourceTypeItem → String
  | .fixed type => type.name
  | .proxy => "Proxy"
  | .mapping => "mapping"
  | .storage => "storage"
  | .memory => "memory"
  | .calldata => "calldata"
  | .returndata => "returndata"
  | .array => "array"
  | .dynArray => "DynArray"
  | .arraySlice => "arraySlice"
  | .memref => "memref"
  | .string => "string"

def modulePath : SourceTypeItem → List String
  | .fixed type =>
      if type.signed then ["signed"]
      else if type.width == .w256 then ["std"] else ["unsigned"]
  | _ => ["std"]

/-- Test a resolved definition, including the empty declaration that std
uses for the opaque string. A same-named declaration in another library or
module, or a visible alias before expansion, has its own identity. -/
def isDeclaration (item : SourceTypeItem) (declaration : ProgramDeclaration) : Bool :=
  declaration.id.moduleId.library == .standard &&
    declaration.id.moduleId.path.segments.map (·.text) == item.modulePath &&
    declaration.name == some item.name &&
    match declaration.source.value with
    | .enum source => item != .string ||
        (declaration.genericParameters.isEmpty && source.value.constructors.isEmpty)
    | _ => false

/-- The actual catalog row for a standard language item, independent of
source order. Ordinary name lookup still observes the caller's imports. -/
def declaration? (item : SourceTypeItem) (environment : ProgramEnvironment) :
    Option ProgramDeclaration :=
  environment.declarations.find? item.isDeclaration

end SourceTypeItem

end Solcore.Frontend
