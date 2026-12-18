pragma solcore;

import { ABIAttribs as Attr, Proxy, uint256 } from std;
import * from std.Generic;
import { ABIDeriving as Codecs } from std.ABIGeneric;

enum Row {
    Row(uint256)
}

impl Attr<Row> {
    function headSize(ty: Proxy<Row>) returns (word) {
        return 32;
    }
    function isStatic(ty: Proxy<Row>) returns (bool) {
        return true;
    }
}
