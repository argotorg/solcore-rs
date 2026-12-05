pragma solcore;
import * from std.Generic;
enum Payload<a> { Empty, One((a,word)), Many(word,a,word) }
