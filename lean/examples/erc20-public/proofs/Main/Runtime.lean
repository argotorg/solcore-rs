import Main.Entry
import Main.Selected
import Solcore.Prove.Project.Entry.Command

namespace MiniERC20

solcore_entry_frame approve_returns using approve_framed
solcore_entry_frame mint_returns using mint_framed
solcore_entry_frame transferFrom_holder using holder_framed
solcore_entry_frame transferFrom_allowed using allowed_framed
solcore_entry_frame transferFrom_insufficient using insufficient_framed
solcore_entry_frame run_returns using run_framed
attribute [solcore_entry_premise] RunConditions.enter
attribute [solcore_entry_memory] approve_freePtr mint_freePtr transfer_freePtr allowed_freePtr run_freePtr

solcore_entry ERC20["approve"] using approve_returns as approve_entry
solcore_entry ERC20["mint"] using mint_returns as mint_entry
solcore_entry ERC20["transferFrom"] using transferFrom_holder as transferFrom_holder_entry
solcore_entry ERC20["transferFrom"] using transferFrom_allowed as transferFrom_allowed_entry
solcore_entry ERC20["transferFrom"] using transferFrom_insufficient as transferFrom_insufficient_entry
solcore_entry ERC20["run"] using run_returns as run_entry

end MiniERC20
