pragma solcore;

import * from std;
import * from std.external;

export { IValues };

type Note = (uint256, memory<string>);

interface IValues {
    function record(p: (uint256, uint256));
    function label(p: Note) returns (Note);
    function shift(by: uint256, p: Note) returns (uint256, Note);
}
