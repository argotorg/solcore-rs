import Solcore.Frontend.SourceCoreExecution

/-!
# Public source compiler

The public API of the native compiler, exported from `SourceCoreExecution`. It adds no evaluator of
its own.
-/

/-! The public source compiler is the common Core execution API. These exports
name the same compiled artifacts, values, sessions and checkpoints; no separate
compiler or execution representation is introduced here. -/
namespace Solcore.Frontend.SourceCompiler

export SourceCoreExecution
  (Seed Key Options Value Handle RunOptions CompileError Compiled
   prepare compileChecked compile compileEntryChecked compileEntry
   StaticWordRoot StaticWordProgram compileStaticWordChecked compileStaticWord
   Artifact Session Bootstrap BootResult Checkpoint Authentication Completion Outcome
   Snapshot PrefixSnapshot RestoredSnapshot
   compileChecked_program compile_checked_source compileEntry_checked_source
   compileStaticWordChecked_program compileStaticWord_checked_source)

namespace Seed
export SourceCoreCompiler.Seed (declaration named)
end Seed

namespace Value
export SourceCorePublicValues.Value
  (unit bool word integer product constructed mapping proxy function type)
end Value

namespace Handle
export SourceCorePublicValues.Handle (sourceType)
end Handle

namespace Options
export SourceCoreCompiler.Options (checkingFuel specializationBudget compilationFuel stagingFuel)
end Options

namespace RunOptions
export SourceCoreExecution.RunOptions (inputValidationFuel executionFuel outputValidationFuel)
end RunOptions

namespace CompileError
export SourceCoreExecution.CompileError (compilation preparation discovery)
end CompileError

namespace Compiled
export SourceCoreExecution.Compiled
  (program plan roots keys rootCount root? «open» openWithReceipt plan_validated)
end Compiled

namespace StaticWordRoot
export SourceCoreExecution.StaticWordRoot (metadata root)
end StaticWordRoot

namespace StaticWordProgram
export SourceCoreExecution.StaticWordProgram (compiled roots count rootForSelector?)
end StaticWordProgram

namespace Artifact
export SourceCoreExecution.Artifact
  (keys rootCount root? bootstrap bootstrapWithReceipt bootstrapFromPrefix preparePrefix CompiledAt IndexedAt)
end Artifact

namespace Bootstrap
export SourceCoreExecution.Bootstrap (resume FreshAt IndexedAt ReadyAt ready_indexed)
end Bootstrap

namespace BootResult
export SourceCoreExecution.BootResult (ready outOfFuel error)
end BootResult

namespace Session
export SourceCoreExecution.Session
  (heapSize functionCount start startHandlePacked Authenticates authenticate
   diagnostic handleDiagnostic named namedWithReceipt NamedIssuedAt builtin builtinWithReceipt BuiltinIssuedAt
   SameRuntime run runWithReceipt RunAt IndexedAt start_indexed
   invokePacked snapshot restoreSnapshot)
end Session

namespace Checkpoint
export SourceCoreExecution.Checkpoint (heapSize diagnostic resume resumeWithReceipt ResumeAt IndexedAt snapshot)
end Checkpoint

namespace Authentication
export SourceCoreExecution.Authentication (typed)
end Authentication

namespace Completion
export SourceCoreExecution.Completion (value sourceType session boundaryFuel typed IndexedAt)
end Completion

namespace Outcome
export SourceCoreExecution.Outcome (succeeded failed outOfFuel exportError)
end Outcome

namespace Snapshot
export SourceCoreExecution.Snapshot
  (cells heapSize nativeHeapSize pendingAllocation cellAt? «prefix» prefixSize exportPrefix exportPrefix_length restore restore_native_size)
end Snapshot

namespace PrefixSnapshot
export SourceCoreExecution.PrefixSnapshot (cells heapSize)
end PrefixSnapshot

namespace RestoredSnapshot
export SourceCoreExecution.RestoredSnapshot (ready suspended)
end RestoredSnapshot

end Solcore.Frontend.SourceCompiler
